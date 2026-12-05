module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "Constituents of graded
   Lie algebras of maximal class and chain lengths of thin Lie algebras", arXiv:2011.04110 (v1),
   https://arxiv.org/abs/2011.04110v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04110.ThinDiamonds
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Concrete Infinite-Dimensional Graded Lie Algebra Witness

Explicit infinite-dimensional graded Lie algebra inhabiting the core predicates of
`arXiv:2011.04110v1` under standard Lean axioms:

* **`FiliformMaxClass F`**: the standard infinite-dimensional metabelian graded Lie algebra of
  maximal class over an arbitrary field $F$, with $L_1 = \mathrm{span}\{y, x_1\}$ and
  $L_n = \mathrm{span}\{x_n\}$ ($n \ge 2$), satisfying `[y, x_1] = x_2` and `[x_n, x_1] = x_{n+1}`
  for $n \ge 2$.

## Main declarations

* `Papers.arxiv_2011_04110.FiliformMaxClass` and `Papers.arxiv_2011_04110.filiformGrading`:
  carrier and $\mathbb{N}$-grading of the infinite-dimensional filiform graded Lie algebra of
  maximal class.
* `Papers.arxiv_2011_04110.isGradedLieAlgebraOfMaximalClass_filiform`,
  `Papers.arxiv_2011_04110.isMetabelian_filiform`, and
  `Papers.arxiv_2011_04110.filiform_witness_rat_and_zmod3`: verification that
  `FiliformMaxClass F` is a metabelian graded Lie algebra of maximal class over any field $F$
  (and concretely over $\mathbb{Q}$ and $\mathbb{F}_3$).

## Source correspondence

* Section 1 (, lines 126–171) and Section 4 (,
  lines 645–646, 859–860) of `Chain_lengths.tex`
  (`arXiv:2011.04110v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

/-! ### Infinite-dimensional filiform graded Lie algebra of maximal class -/

/-- Carrier for the infinite-dimensional filiform graded Lie algebra of maximal class over $F$,
where index `0` represents $y \in L_1$ and index `n + 1` represents $x_{n+1} \in L_{n+1}$. -/
@[ext]
structure FiliformMaxClass (F : Type*) [Field F] where
  /-- Underlying finitely supported coordinate sequence on $\{y, x_1, x_2, \dots\}$. -/
  toFinsupp : ℕ →₀ F

namespace FiliformMaxClass

/-- Basis vector of `FiliformMaxClass F` (`0` gives $y$, `n + 1` gives $x_{n+1}$). -/
noncomputable def basis {F : Type*} [Field F] (n : ℕ) : FiliformMaxClass F :=
  ⟨Finsupp.single n 1⟩

noncomputable instance {F : Type*} [Field F] : Zero (FiliformMaxClass F) :=
  ⟨⟨0⟩⟩

noncomputable instance {F : Type*} [Field F] : Add (FiliformMaxClass F) :=
  ⟨fun u v ↦ ⟨u.toFinsupp + v.toFinsupp⟩⟩

noncomputable instance {F : Type*} [Field F] : Neg (FiliformMaxClass F) :=
  ⟨fun u ↦ ⟨-u.toFinsupp⟩⟩

noncomputable instance {F : Type*} [Field F] : Sub (FiliformMaxClass F) :=
  ⟨fun u v ↦ ⟨u.toFinsupp - v.toFinsupp⟩⟩

noncomputable instance {F : Type*} [Field F] : SMul ℕ (FiliformMaxClass F) :=
  ⟨fun n u ↦ ⟨n • u.toFinsupp⟩⟩

noncomputable instance {F : Type*} [Field F] : SMul ℤ (FiliformMaxClass F) :=
  ⟨fun n u ↦ ⟨n • u.toFinsupp⟩⟩

noncomputable instance {F : Type*} [Field F] : SMul F (FiliformMaxClass F) :=
  ⟨fun c u ↦ ⟨c • u.toFinsupp⟩⟩

@[simp] lemma zero_toFinsupp {F : Type*} [Field F] :
    (0 : FiliformMaxClass F).toFinsupp = 0 := rfl

@[simp] lemma add_toFinsupp {F : Type*} [Field F] (u v : FiliformMaxClass F) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := rfl

@[simp] lemma neg_toFinsupp {F : Type*} [Field F] (u : FiliformMaxClass F) :
    (-u).toFinsupp = -u.toFinsupp := rfl

@[simp] lemma sub_toFinsupp {F : Type*} [Field F] (u v : FiliformMaxClass F) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := rfl

@[simp] lemma smul_toFinsupp {F : Type*} [Field F] (c : F) (u : FiliformMaxClass F) :
    (c • u).toFinsupp = c • u.toFinsupp := rfl

@[simp] lemma basis_toFinsupp {F : Type*} [Field F] (n : ℕ) :
    (basis (F := F) n).toFinsupp = Finsupp.single n 1 := by
  unfold basis; rfl

noncomputable instance {F : Type*} [Field F] : AddCommGroup (FiliformMaxClass F) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by
    ext k; exact congrArg (fun f : ℕ →₀ F ↦ f k) (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := by
    ext k; exact congrArg (fun f : ℕ →₀ F ↦ f k) (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

noncomputable instance {F : Type*} [Field F] : Module F (FiliformMaxClass F) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul c d a := by ext; exact mul_smul _ _ _
  smul_zero c := by ext k; simp
  smul_add c a b := by ext k; simp [smul_add]
  add_smul c d a := by ext k; simp [add_smul]
  zero_smul a := by ext k; simp

/-- Coefficient formula for the filiform Lie bracket `[u, v]`. -/
@[expose] def bracketCoeff {F : Type*} [Field F] (u v : FiliformMaxClass F) : ℕ → F
  | 0 => 0
  | 1 => 0
  | 2 => u.toFinsupp 0 * v.toFinsupp 1 - u.toFinsupp 1 * v.toFinsupp 0
  | n + 3 => u.toFinsupp (n + 2) * v.toFinsupp 1 - u.toFinsupp 1 * v.toFinsupp (n + 2)

@[simp] lemma bracketCoeff_zero {F : Type*} [Field F] (u v : FiliformMaxClass F) :
    bracketCoeff u v 0 = 0 := rfl

@[simp] lemma bracketCoeff_one {F : Type*} [Field F] (u v : FiliformMaxClass F) :
    bracketCoeff u v 1 = 0 := rfl

@[simp] lemma bracketCoeff_two {F : Type*} [Field F] (u v : FiliformMaxClass F) :
    bracketCoeff u v 2 = u.toFinsupp 0 * v.toFinsupp 1 - u.toFinsupp 1 * v.toFinsupp 0 := rfl

@[simp] lemma bracketCoeff_add_three {F : Type*} [Field F] (u v : FiliformMaxClass F) (n : ℕ) :
    bracketCoeff u v (n + 3) =
      u.toFinsupp (n + 2) * v.toFinsupp 1 - u.toFinsupp 1 * v.toFinsupp (n + 2) := rfl

noncomputable instance {F : Type*} [Field F] :
    Bracket (FiliformMaxClass F) (FiliformMaxClass F) where
  bracket u v :=
    ⟨Finsupp.onFinset
      (insert 2 (u.toFinsupp.support.image (· + 1) ∪ v.toFinsupp.support.image (· + 1)))
      (bracketCoeff u v) fun k hk ↦ by
        rcases k with _ | _ | _ | n
        · exact absurd rfl hk
        · exact absurd rfl hk
        · simp
        · simp only [bracketCoeff_add_three, ne_eq] at hk
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finsupp.mem_support_iff]
          right
          by_cases hu : u.toFinsupp (n + 2) = 0
          · right; refine ⟨n + 2, ?_, rfl⟩
            intro hv; apply hk; simp [hu, hv]
          · left; exact ⟨n + 2, hu, rfl⟩⟩

@[simp] lemma bracket_toFinsupp_apply {F : Type*} [Field F] (u v : FiliformMaxClass F) (k : ℕ) :
    ⁅u, v⁆.toFinsupp k = bracketCoeff u v k := by
  simp [Bracket.bracket]

noncomputable instance {F : Type*} [Field F] : LieRing (FiliformMaxClass F) where
  add_lie u₁ u₂ v := by
    ext k
    simp only [add_toFinsupp, Finsupp.coe_add, Pi.add_apply, bracket_toFinsupp_apply]
    rcases k with _ | _ | _ | n <;> simp <;> ring
  lie_add u v₁ v₂ := by
    ext k
    simp only [add_toFinsupp, Finsupp.coe_add, Pi.add_apply, bracket_toFinsupp_apply]
    rcases k with _ | _ | _ | n <;> simp <;> ring
  lie_self u := by
    ext k
    simp only [zero_toFinsupp, Finsupp.coe_zero, Pi.zero_apply, bracket_toFinsupp_apply]
    rcases k with _ | _ | _ | n <;> simp <;> ring
  leibniz_lie u v w := by
    ext k
    simp only [add_toFinsupp, Finsupp.coe_add, Pi.add_apply, bracket_toFinsupp_apply]
    rcases k with _ | _ | _ | _ | n <;> simp [bracketCoeff] <;> ring

noncomputable instance {F : Type*} [Field F] : LieAlgebra F (FiliformMaxClass F) where
  lie_smul c u v := by
    ext k
    simp only [smul_toFinsupp, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      bracket_toFinsupp_apply]
    rcases k with _ | _ | _ | n <;> simp <;> ring

@[simp] lemma bracket_basis_zero_one {F : Type*} [Field F] :
    ⁅(basis (F := F) 0), (basis (F := F) 1)⁆ = basis 2 := by
  ext k; rcases k with _ | _ | _ | n <;> simp

@[simp] lemma bracket_basis_succ_one {F : Type*} [Field F] (n : ℕ) :
    ⁅(basis (F := F) (n + 2)), (basis (F := F) 1)⁆ = basis (n + 3) := by
  ext k; rcases k with _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp only [bracket_toFinsupp_apply, bracketCoeff_add_three, basis_toFinsupp,
      Finsupp.single_apply]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp

end FiliformMaxClass

/-- $\mathbb{N}$-grading of `FiliformMaxClass F`: $L_0 = 0$, $L_1 = \mathrm{span}\{y, x_1\}$, and
$L_{n+2} = \mathrm{span}\{x_{n+2}\}$. -/
@[expose] noncomputable def filiformGrading (F : Type*) [Field F] :
    ℕ → Submodule F (FiliformMaxClass F)
  | 0 => ⊥
  | 1 => Submodule.span F {FiliformMaxClass.basis 0, FiliformMaxClass.basis 1}
  | n + 2 => Submodule.span F {FiliformMaxClass.basis (n + 2)}

private lemma filiform_mem_graded_iff {F : Type*} [Field F] (u : FiliformMaxClass F) :
    ∀ i : ℕ, u ∈ filiformGrading F i ↔
      (i = 0 ∧ u = 0) ∨
      (i = 1 ∧ ∀ k : ℕ, 2 ≤ k → u.toFinsupp k = 0) ∨
      (2 ≤ i ∧ ∀ k : ℕ, k ≠ i → u.toFinsupp k = 0)
  | 0 => by
      simp [filiformGrading]
  | 1 => by
      simp only [filiformGrading, one_ne_zero, false_and, true_and, Nat.not_ofNat_le_one,
        or_false, false_or]
      constructor
      · intro hu
        rw [Submodule.mem_span_pair] at hu
        obtain ⟨a, b, rfl⟩ := hu
        intro k hk
        simp [show 0 ≠ k by omega, show 1 ≠ k by omega]
      · intro hu
        rw [Submodule.mem_span_pair]
        refine ⟨u.toFinsupp 0, u.toFinsupp 1, ?_⟩
        ext k
        rcases k with _ | _ | m
        · simp
        · simp
        · simp [hu (m + 2) (by omega)]
  | n + 2 => by
      simp only [filiformGrading, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
        show n + 2 ≠ 1 by omega, show 2 ≤ n + 2 by omega, true_and, false_or]
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩ k hk
        simp [hk.symm]
      · intro hu
        refine ⟨u.toFinsupp (n + 2), ?_⟩
        ext k
        by_cases hk : k = n + 2
        · subst hk; simp
        · simp [hu k hk, hk]

/-- Homogeneous projection of `u : FiliformMaxClass F` onto degree `i`. -/
noncomputable def filiformPiece {F : Type*} [Field F] (u : FiliformMaxClass F) :
    ∀ i : ℕ, filiformGrading F i
  | 0 => ⟨0, by simp [filiformGrading]⟩
  | 1 => ⟨⟨Finsupp.single 0 (u.toFinsupp 0) + Finsupp.single 1 (u.toFinsupp 1)⟩, by
      rw [filiform_mem_graded_iff]
      right; left; refine ⟨rfl, fun k hk ↦ ?_⟩
      simp [show 0 ≠ k by omega, show 1 ≠ k by omega]⟩
  | n + 2 => ⟨⟨Finsupp.single (n + 2) (u.toFinsupp (n + 2))⟩, by
      rw [filiform_mem_graded_iff]
      right; right; refine ⟨by omega, fun k hk ↦ ?_⟩
      simp [hk.symm]⟩

private lemma filiform_finset_sum_toFinsupp {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (f : ι → FiliformMaxClass F) (k : ℕ) :
    (∑ i ∈ s, f i).toFinsupp k = ∑ i ∈ s, (f i).toFinsupp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FiliformMaxClass.add_toFinsupp,
      Finsupp.coe_add, Pi.add_apply, ih]

private lemma filiform_dfinsupp_finset_sum_apply {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (f : ι → DirectSum ℕ (fun i ↦ filiformGrading F i)) (i : ℕ) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply, ih]

noncomputable instance (F : Type*) [Field F] : DirectSum.Decomposition (filiformGrading F) where
  decompose' u :=
    ∑ i ∈ insert 1 (u.toFinsupp.support.image fun k ↦ if k = 0 then 1 else k),
      DirectSum.of (fun i ↦ filiformGrading F i) i (filiformPiece u i)
  left_inv u := by
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    ext k
    rw [filiform_finset_sum_toFinsupp]
    rcases k with _ | _ | n
    · rw [Finset.sum_eq_single 1]
      · simp [filiformPiece]
      · intro b _ hb1
        rcases b with _ | _ | m
        · simp [filiformPiece]
        · exact absurd rfl hb1
        · simp [filiformPiece]
      · intro hnot; exact absurd (Finset.mem_insert_self _ _) hnot
    · rw [Finset.sum_eq_single 1]
      · simp [filiformPiece]
      · intro b _ hb1
        rcases b with _ | _ | m
        · simp [filiformPiece]
        · exact absurd rfl hb1
        · simp [filiformPiece]
      · intro hnot; exact absurd (Finset.mem_insert_self _ _) hnot
    · by_cases hu : u.toFinsupp (n + 2) = 0
      · rw [hu]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rcases b with _ | _ | m
        · simp [filiformPiece]
        · simp [filiformPiece]
        · by_cases hnm : m = n
          · subst hnm; simp [filiformPiece, hu]
          · simp only [filiformPiece, Finsupp.single_apply, show m + 2 ≠ n + 1 + 1 by omega,
              ite_false]
      · rw [Finset.sum_eq_single (n + 2)]
        · simp [filiformPiece]
        · intro b _ hbn
          rcases b with _ | _ | m
          · simp [filiformPiece]
          · simp [filiformPiece]
          · simp only [filiformPiece, Finsupp.single_apply, show m + 2 ≠ n + 1 + 1 by omega,
              ite_false]
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨n + 2, Finsupp.mem_support_iff.mpr hu, by simp⟩)
  right_inv d := by
    classical
    refine DFinsupp.ext fun i ↦ Subtype.ext ?_
    change ((∑ j ∈ insert 1
      (((DirectSum.coeAddMonoidHom (filiformGrading F)) d).toFinsupp.support.image
        fun m ↦ if m = 0 then 1 else m),
      DirectSum.of (fun r ↦ filiformGrading F r) j
        (filiformPiece ((DirectSum.coeAddMonoidHom (filiformGrading F)) d) j)) i :
      FiliformMaxClass F) = (d i : FiliformMaxClass F)
    rw [filiform_dfinsupp_finset_sum_apply, Submodule.coe_sum]
    ext k
    rw [filiform_finset_sum_toFinsupp]
    have hd_all : ∀ j : ℕ, (d j : FiliformMaxClass F) ∈ filiformGrading F j := fun j ↦ (d j).2
    have htot : (DirectSum.coeAddMonoidHom (filiformGrading F)) d =
        ∑ j ∈ d.support, (d j : FiliformMaxClass F) := by
      have hsing : d.sum DFinsupp.single = d := DFinsupp.sum_single
      conv_lhs => rw [← hsing]
      rw [DFinsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact DirectSum.coeAddMonoidHom_of (filiformGrading F) j (d j)
    have hsum_zero :
        ((DirectSum.coeAddMonoidHom (filiformGrading F)) d).toFinsupp 0 =
          (d 1 : FiliformMaxClass F).toFinsupp 0 := by
      rw [htot, filiform_finset_sum_toFinsupp]
      by_cases h1 : (1 : ℕ) ∈ d.support
      · rw [Finset.sum_eq_single 1]
        · intro j _ hj1
          have hj := (filiform_mem_graded_iff _ j).mp (hd_all j)
          rcases hj with ⟨rfl, hj0⟩ | ⟨rfl, _⟩ | ⟨hj2, hjk⟩
          · simp [hj0]
          · exact absurd rfl hj1
          · exact hjk 0 (by omega)
        · intro hnot; exact absurd h1 hnot
      · have hd1 : d 1 = 0 := DFinsupp.notMem_support_iff.mp h1
        rw [hd1, ZeroMemClass.coe_zero, FiliformMaxClass.zero_toFinsupp, Finsupp.coe_zero,
          Pi.zero_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ 1 := fun heq ↦ h1 (heq ▸ hj)
        have hj' := (filiform_mem_graded_iff _ j).mp (hd_all j)
        rcases hj' with ⟨rfl, hj0⟩ | ⟨rfl, _⟩ | ⟨hj2, hjk⟩
        · simp [hj0]
        · exact absurd rfl hj1
        · exact hjk 0 (by omega)
    have hsum_pos (m : ℕ) (hm_pos : 1 ≤ m) :
        ((DirectSum.coeAddMonoidHom (filiformGrading F)) d).toFinsupp m =
          (d m : FiliformMaxClass F).toFinsupp m := by
      rw [htot, filiform_finset_sum_toFinsupp]
      by_cases hm : m ∈ d.support
      · rw [Finset.sum_eq_single m]
        · intro j _ hjm
          have hj := (filiform_mem_graded_iff _ j).mp (hd_all j)
          rcases hj with ⟨rfl, hj0⟩ | ⟨rfl, hj1⟩ | ⟨hj2, hjk⟩
          · simp [hj0]
          · exact hj1 m (by omega)
          · exact hjk m hjm.symm
        · intro hnot; exact absurd hm hnot
      · have hdm0 : d m = 0 := DFinsupp.notMem_support_iff.mp hm
        rw [hdm0, ZeroMemClass.coe_zero, FiliformMaxClass.zero_toFinsupp, Finsupp.coe_zero,
          Pi.zero_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j ≠ m := fun heq ↦ hm (heq ▸ hj)
        have hj' := (filiform_mem_graded_iff _ j).mp (hd_all j)
        rcases hj' with ⟨rfl, hj0⟩ | ⟨rfl, hj1⟩ | ⟨hj2, hjk⟩
        · simp [hj0]
        · exact hj1 m (by omega)
        · exact hjk m hjm.symm
    have hcoeff : ∀ j : ℕ, j ≠ i →
        ((DirectSum.of (fun r ↦ filiformGrading F r) j
          (filiformPiece ((DirectSum.coeAddMonoidHom (filiformGrading F)) d) j))
          i : FiliformMaxClass F).toFinsupp k = 0 := by
      intro j hji
      rw [DirectSum.of_eq_of_ne _ _ _ hji.symm]
      simp
    by_cases himem : i ∈ insert 1
        (((DirectSum.coeAddMonoidHom (filiformGrading F)) d).toFinsupp.support.image
          fun m ↦ if m = 0 then 1 else m)
    · rw [Finset.sum_eq_single i]
      · rw [DirectSum.of_eq_same]
        have hi := (filiform_mem_graded_iff _ i).mp (hd_all i)
        rcases i with _ | _ | m
        · rcases hi with ⟨_, hi0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · simp [filiformPiece, hi0]
          · omega
          · omega
        · rcases k with _ | _ | r
          · simp [filiformPiece, hsum_zero]
          · simp [filiformPiece, hsum_pos 1 le_rfl]
          · rcases hi with ⟨h0, _⟩ | ⟨_, hik⟩ | ⟨h2, _⟩
            · omega
            · simp [filiformPiece, hik (r + 2) (by omega)]
            · omega
        · by_cases hmk : m + 2 = k
          · subst hmk; simp [filiformPiece, hsum_pos (m + 2) (by omega)]
          · rcases hi with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hik⟩
            · omega
            · omega
            · simp [filiformPiece, hmk, hik k (Ne.symm hmk)]
      · intro j _ hji; exact hcoeff j hji
      · intro hnot; exact absurd himem hnot
    · rw [Finset.sum_eq_zero (fun j _ ↦ hcoeff j (fun hji ↦ himem (hji ▸ ‹_›)))]
      symm
      have hi := (filiform_mem_graded_iff _ i).mp (hd_all i)
      rcases i with _ | _ | m
      · rcases hi with ⟨_, hi0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · simp [hi0]
        · omega
        · omega
      · exact absurd (Finset.mem_insert_self _ _) himem
      · by_cases hzero : ((DirectSum.coeAddMonoidHom (filiformGrading F)) d).toFinsupp (m + 2) = 0
        · rw [hsum_pos (m + 2) (by omega)] at hzero
          by_cases hmk : m + 2 = k
          · subst hmk; exact hzero
          · rcases hi with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hik⟩
            · omega
            · omega
            · exact hik k (Ne.symm hmk)
        · exfalso; apply himem
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m + 2, Finsupp.mem_support_iff.mpr hzero, by simp⟩)

noncomputable instance (F : Type*) [Field F] :
    SetLike.GradedBracket (filiformGrading F) (filiformGrading F) where
  bracket_mem {i j u v} hu hv := by
    rw [vadd_eq_add]
    rw [filiform_mem_graded_iff] at hu hv
    rcases hu with ⟨_, rfl⟩ | ⟨hi1, hu1⟩ | ⟨hi2, hui⟩
    · rw [zero_lie]; exact Submodule.zero_mem _
    · rcases hv with ⟨_, rfl⟩ | ⟨hj1, hv1⟩ | ⟨hj2, hvj⟩
      · rw [lie_zero]; exact Submodule.zero_mem _
      · rw [filiform_mem_graded_iff]
        right; right; refine ⟨by omega, fun k hk ↦ ?_⟩
        rcases k with _ | _ | _ | n
        · simp
        · simp
        · omega
        · simp [hu1 (n + 2) (by omega), hv1 (n + 2) (by omega)]
      · rw [filiform_mem_graded_iff]
        right; right; refine ⟨by omega, fun k hk ↦ ?_⟩
        rcases k with _ | _ | _ | n
        · simp
        · simp
        · simp [hvj 0 (by omega), hvj 1 (by omega)]
        · simp [hu1 (n + 2) (by omega), hvj (n + 2) (by omega)]
    · rcases hv with ⟨_, rfl⟩ | ⟨hj1, hv1⟩ | ⟨hj2, hvj⟩
      · rw [lie_zero]; exact Submodule.zero_mem _
      · rw [filiform_mem_graded_iff]
        right; right; refine ⟨by omega, fun k hk ↦ ?_⟩
        rcases k with _ | _ | _ | n
        · simp
        · simp
        · simp [hui 0 (by omega), hui 1 (by omega)]
        · simp [hui (n + 2) (by omega), hv1 (n + 2) (by omega)]
      · rw [filiform_mem_graded_iff]
        right; right; refine ⟨by omega, fun k _ ↦ ?_⟩
        rcases k with _ | _ | _ | n
        · simp
        · simp
        · simp [hui 0 (by omega), hui 1 (by omega)]
        · simp [hui 1 (by omega), hvj 1 (by omega)]

noncomputable instance (F : Type*) [Field F] : GradedLieAlgebra (filiformGrading F) where

/-- The filiform algebra `FiliformMaxClass F` is an infinite-dimensional graded Lie algebra of
maximal class over any field $F$. -/
theorem isGradedLieAlgebraOfMaximalClass_filiform (F : Type*) [Field F] :
    IsGradedLieAlgebraOfMaximalClass F (filiformGrading F) := by
  rw [isGradedLieAlgebraOfMaximalClass_def]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hfin
    let N := Module.finrank F (FiliformMaxClass F) + 1
    have hli : LinearIndependent F
        (fun i : Fin N ↦ FiliformMaxClass.basis (F := F) i.1) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have hi := congrArg (fun u : FiliformMaxClass F ↦ u.toFinsupp i.1) hc
      rw [filiform_finset_sum_toFinsupp, FiliformMaxClass.zero_toFinsupp, Finsupp.coe_zero,
        Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro b _ hbi
        have hval : b.1 ≠ i.1 := fun h ↦ hbi (Fin.ext h)
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hcard
    omega
  · have hli : LinearIndependent F
        ![(FiliformMaxClass.basis (F := F) 0), (FiliformMaxClass.basis (F := F) 1)] := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      rw [Fin.sum_univ_two] at hc
      fin_cases i
      · have h0 := congrArg (fun u : FiliformMaxClass F ↦ u.toFinsupp 0) hc
        simpa using h0
      · have h1 := congrArg (fun u : FiliformMaxClass F ↦ u.toFinsupp 1) hc
        simpa using h1
    have hrange : Set.range
        ![(FiliformMaxClass.basis (F := F) 0), (FiliformMaxClass.basis (F := F) 1)] =
        {FiliformMaxClass.basis 0, FiliformMaxClass.basis 1} := by
      ext z; simp [or_comm]
    change Module.finrank F
      (Submodule.span F ({FiliformMaxClass.basis (F := F) 0, FiliformMaxClass.basis 1} :
        Set (FiliformMaxClass F))) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
    change Module.finrank F
      (Submodule.span F ({FiliformMaxClass.basis (F := F) (n + 2)} :
        Set (FiliformMaxClass F))) ≤ 1
    have hne : (FiliformMaxClass.basis (F := F) (n + 2)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : FiliformMaxClass F ↦ u.toFinsupp (n + 2)) h0
      simp at h1
    rw [finrank_span_singleton hne]
  · intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    cases m with
    | zero =>
      change Submodule.span F
        { ⁅u, w⁆ | (u ∈ filiformGrading F 1) (w ∈ filiformGrading F 1) } =
        Submodule.span F ({FiliformMaxClass.basis (F := F) 2} : Set (FiliformMaxClass F))
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, hu, w, hw, rfl⟩
        change u ∈ Submodule.span F {FiliformMaxClass.basis 0, FiliformMaxClass.basis 1} at hu
        change w ∈ Submodule.span F {FiliformMaxClass.basis 0, FiliformMaxClass.basis 1} at hw
        rw [Submodule.mem_span_pair] at hu hw
        obtain ⟨a, b, rfl⟩ := hu
        obtain ⟨c, d, rfl⟩ := hw
        change _ ∈ Submodule.span F ({FiliformMaxClass.basis (F := F) 2} :
          Set (FiliformMaxClass F))
        rw [Submodule.mem_span_singleton]
        refine ⟨a * d - b * c, ?_⟩
        ext k; rcases k with _ | _ | _ | n <;> simp; ring
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨FiliformMaxClass.basis 0,
          Submodule.subset_span (Set.mem_insert _ _),
          FiliformMaxClass.basis 1,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          FiliformMaxClass.bracket_basis_zero_one⟩
    | succ r =>
      change Submodule.span F
        { ⁅u, w⁆ | (u ∈ filiformGrading F (r + 2)) (w ∈ filiformGrading F 1) } =
        Submodule.span F ({FiliformMaxClass.basis (F := F) (r + 3)} : Set (FiliformMaxClass F))
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, hu, w, hw, rfl⟩
        change u ∈ Submodule.span F ({FiliformMaxClass.basis (F := F) (r + 2)} :
          Set (FiliformMaxClass F)) at hu
        change w ∈ Submodule.span F ({FiliformMaxClass.basis (F := F) 0,
          FiliformMaxClass.basis 1} : Set (FiliformMaxClass F)) at hw
        rw [Submodule.mem_span_singleton] at hu
        rw [Submodule.mem_span_pair] at hw
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨c, d, rfl⟩ := hw
        change _ ∈ Submodule.span F ({FiliformMaxClass.basis (F := F) (r + 3)} :
          Set (FiliformMaxClass F))
        rw [Submodule.mem_span_singleton]
        refine ⟨a * d, ?_⟩
        ext k; rcases k with _ | _ | _ | n
        · simp
        · simp
        · simp
        · simp only [FiliformMaxClass.bracket_toFinsupp_apply,
            FiliformMaxClass.bracketCoeff_add_three, FiliformMaxClass.smul_toFinsupp,
            FiliformMaxClass.add_toFinsupp, FiliformMaxClass.basis_toFinsupp,
            Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
            Finsupp.single_apply, smul_eq_mul]
          have h0 : r + 2 ≠ 1 := by omega
          have hz0 : (0 : ℕ) ≠ 1 := by omega
          have hz1 : (0 : ℕ) ≠ r + 2 := by omega
          have ho1 : (1 : ℕ) ≠ r + 2 := by omega
          by_cases hnr : r = n
          · subst hnr
            simp only [h0, hz0, hz1, ho1, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
              sub_zero]
          · have h1 : r + 2 ≠ n + 2 := by omega
            have h2 : r + 3 ≠ n + 3 := by omega
            have hz2 : (0 : ℕ) ≠ n + 2 := by omega
            have ho2 : (1 : ℕ) ≠ n + 2 := by omega
            simp only [h0, h1, h2, hz0, hz2, ho2, ↓reduceIte, mul_zero, zero_mul, add_zero,
              sub_self]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨FiliformMaxClass.basis (r + 2),
          Submodule.subset_span (Set.mem_singleton _),
          FiliformMaxClass.basis 1,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          FiliformMaxClass.bracket_basis_succ_one r⟩

/-- `FiliformMaxClass F` is metabelian ($[[L, L], [L, L]] = 0$). -/
theorem isMetabelian_filiform (F : Type*) [Field F] :
    IsMetabelian F (FiliformMaxClass F) := by
  rw [isMetabelian_iff_abelian_derivedSeries_one]
  refine ⟨fun z₁ z₂ ↦ Subtype.ext ?_⟩
  have hmem (z : LieAlgebra.derivedSeries F (FiliformMaxClass F) 1) (k : ℕ) (hk : k < 2) :
      (z : FiliformMaxClass F).toFinsupp k = 0 := by
    have hz : (z : FiliformMaxClass F) ∈
        (LieModule.lowerCentralSeries F
          (FiliformMaxClass F) (FiliformMaxClass F) 1).toSubmodule := by
      have h1 : LieAlgebra.derivedSeries F (FiliformMaxClass F) 1 =
          LieModule.lowerCentralSeries F (FiliformMaxClass F) (FiliformMaxClass F) 1 := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero, LieModule.lowerCentralSeries_succ,
          LieModule.lowerCentralSeries_zero]
      exact h1 ▸ z.2
    have hsup := lowerCentralSeries_le_iSup_graded (F := F) (ℒ := filiformGrading F) rfl 1 hz
    have hsup' : (z : FiliformMaxClass F) ∈ ⨆ i : Set.Ici 2, filiformGrading F i.1 := by
      simpa only [iSup_subtype] using hsup
    refine Submodule.iSup_induction (motive := fun u ↦ u.toFinsupp k = 0)
      (fun i : Set.Ici 2 ↦ filiformGrading F i.1) hsup' (fun i u hu ↦ ?_) (by simp)
      (fun a b ha hb ↦ by simp [ha, hb])
    have hi2 : 2 ≤ i.1 := i.2
    have hu' := (filiform_mem_graded_iff u i.1).mp hu
    rcases hu' with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, huk⟩
    · omega
    · omega
    · exact huk k (by omega)
  ext k; rcases k with _ | _ | _ | n
  · simp
  · simp
  · simp [hmem z₁ 0 (by omega), hmem z₁ 1 (by omega), hmem z₂ 0 (by omega), hmem z₂ 1 (by omega)]
  · simp [hmem z₁ 1 (by omega), hmem z₂ 1 (by omega)]

/-- Concrete instantiation of `isGradedLieAlgebraOfMaximalClass_filiform` over $\mathbb{Q}$ and
$\mathbb{F}_3$. -/
theorem filiform_witness_rat_and_zmod3 :
    IsGradedLieAlgebraOfMaximalClass ℚ (filiformGrading ℚ) ∧
      IsGradedLieAlgebraOfMaximalClass (ZMod 3) (filiformGrading (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨isGradedLieAlgebraOfMaximalClass_filiform ℚ,
    isGradedLieAlgebraOfMaximalClass_filiform (ZMod 3)⟩

end Papers.arxiv_2011_04110
