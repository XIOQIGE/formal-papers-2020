module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou,
   "Additive Conjucyclic Codes over $\F_{q^2}$: Trace Correspondence and Applications to Quantum
   Codes", arXiv:2007.03963v3, https://arxiv.org/abs/2007.03963. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03963.TraceIsomorphism
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Concrete Examples of Additive Conjucyclic Codes

Formalizes the concrete worked examples from Sections 3 and 4 of `arXiv:2007.03963v3`
(compiled manuscript title: *Additive Conjucyclic Codes over $\F_{q^2}$: A Trace Correspondence and
Quantum Error-Correction*, `Template-AIMS_Mathematics.tex`), together with four supplementary
worked examples retained from an earlier preprint draft:

* **Example 3.3**: Explicit trace isomorphism $\varphi_\beta : \mathbb{F}_9 \to \mathbb{F}_3^2$ and
  its inverse coefficients over $\mathbb{F}_9 = \mathbb{F}_3[\beta]/(\beta^2 + 2\beta + 2)$.
* **Example 3.10**: Squared three-factor decomposition of $x^{22} - 1$ over $\mathbb{F}_4$ and
  the $(11, 4^{12})_{16}$ additive conjucyclic code of length $11$ and $\mathbb{F}_4$-dimension
  $12$.
* **Example 4.14**: Alternating dual-containing property of the $(11, 4^{12})_{16}$ code and the
  resulting pure $[[11, 1, \ge d]]_4$ quantum stabilizer code.
* **Supplementary worked examples (earlier preprint draft, omitted in `v3`)**:
  - `example316*`: $9$-ary additive conjucyclic code of length $3$ and cardinality $27$, together
    with its largest ternary cyclic subcode $\mathcal{H}(\mathscr{C})$ of cardinality $9$.
  - `example317*`: characteristic-$2$ cyclic code $\mathscr{D} = \langle x + 1 \rangle$ with
    $\mathscr{D}^{\perp_e} = \langle 1 + x + \cdots + x^{2n-1} \rangle$ and
    $\mathcal{H}(\mathscr{C}) = \mathbb{F}_q^n$.
  - `example318*`: repetition cyclic code $\mathscr{D} = \langle 1 + x + \cdots + x^{2n-1} \rangle$
    of dimension $1$ and $\mathcal{H}(\mathscr{C}) = \mathscr{C}$.
  - `example49*`: six-factor decomposition of $x^{22} - 1$ over $\mathbb{F}_3$ and the
    $(11, 3^{12})_9$ additive conjucyclic code of length $11$.

## Source correspondence

* Example 3.3 (`Template-AIMS_Mathematics.tex`, lines 268–313)
* Example 3.10 (`Template-AIMS_Mathematics.tex`, lines 451–484)
* Example 4.14 (`Template-AIMS_Mathematics.tex`, lines 720–759)
* Supplementary examples (`example316*`, `example317*`, `example318*`, `example49*`): retained
  from an earlier preprint draft (omitted in `arXiv:2007.03963v3`)
-/

public section

namespace Papers.arxiv_2007_03963

open Polynomial TauCeti

section QuadraticAdjoinHelpers

/-- Finite type instance on a quadratic extension `AdjoinRoot f` via its power basis. -/
@[instance_reducible] noncomputable def quadAdjoinFintype {K : Type*} [Field K] [Fintype K]
    {f : Polynomial K} (hf : f.Monic) : Fintype (AdjoinRoot f) :=
  Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis' hf).dim → K)
    (AdjoinRoot.powerBasis' hf).basis.equivFun.symm

/-- Classical finite type instance on a submodule of a finite ambient module. -/
@[instance_reducible] noncomputable def submoduleFintype {K V : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [Fintype V] (S : Submodule K V) : Fintype S :=
  @Subtype.fintype V (· ∈ S) (Classical.decPred _) ‹Fintype V›

private lemma quadAdjoin_finrank {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) (hdeg : f.natDegree = 2) : Module.finrank K (AdjoinRoot f) = 2 := by
  rw [(AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, hdeg]

private lemma quadAdjoin_linear_rep_eq_iff {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) (hdeg : f.natDegree = 2) {a₁ b₁ a₂ b₂ : K} :
    algebraMap K (AdjoinRoot f) a₁ + algebraMap K (AdjoinRoot f) b₁ * AdjoinRoot.root f =
      algebraMap K (AdjoinRoot f) a₂ + algebraMap K (AdjoinRoot f) b₂ * AdjoinRoot.root f ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 2 := by simpa [pb] using hdeg
  let i₀ : Fin pb.dim := ⟨0, by omega⟩; let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; change 0 = 1 at this; omega
  have hb₀ : pb.basis i₀ = 1 := by rw [pb.basis_eq_pow]; rfl
  have hb₁ : pb.basis i₁ = AdjoinRoot.root f := by rw [pb.basis_eq_pow]; exact pow_one _
  have hsmul : ∀ u v : K,
      algebraMap K (AdjoinRoot f) u + algebraMap K (AdjoinRoot f) v * AdjoinRoot.root f =
        u • pb.basis i₀ + v • pb.basis i₁ := fun u v ↦ by
    rw [hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, mul_one]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  rw [hsmul a₁ b₁, hsmul a₂ b₂] at h
  have hrepr := congrArg pb.basis.repr h
  simp only [map_add, map_smul, Module.Basis.repr_self] at hrepr
  have h0 := congrArg (fun g : Fin pb.dim →₀ K ↦ g i₀) hrepr
  have h1 := congrArg (fun g : Fin pb.dim →₀ K ↦ g i₁) hrepr
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi₀₁, Finsupp.single_eq_of_ne hi₀₁.symm,
    mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private lemma quadAdjoin_exists_linear_rep {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) (hdeg : f.natDegree = 2) (x : AdjoinRoot f) :
    ∃ a b : K,
      x = algebraMap K (AdjoinRoot f) a + algebraMap K (AdjoinRoot f) b * AdjoinRoot.root f := by
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 2 := by simpa [pb] using hdeg
  let i₀ : Fin pb.dim := ⟨0, by omega⟩; let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hb₀ : pb.basis i₀ = 1 := by rw [pb.basis_eq_pow]; rfl
  have hb₁ : pb.basis i₁ = AdjoinRoot.root f := by rw [pb.basis_eq_pow]; exact pow_one _
  refine ⟨pb.basis.repr x i₀, pb.basis.repr x i₁, ?_⟩
  calc x = ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i := (pb.basis.sum_repr x).symm
    _ = ∑ j : Fin 2,
          pb.basis.repr x ((finCongr hdim).symm j) • pb.basis ((finCongr hdim).symm j) :=
        Fintype.sum_equiv (finCongr hdim) _ _ (fun i ↦ by simp)
    _ = pb.basis.repr x i₀ • pb.basis i₀ + pb.basis.repr x i₁ • pb.basis i₁ := by
        rw [Fin.sum_univ_two]; rfl
    _ = algebraMap K (AdjoinRoot f) (pb.basis.repr x i₀) +
          algebraMap K (AdjoinRoot f) (pb.basis.repr x i₁) * AdjoinRoot.root f := by
        rw [hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, mul_one]

end QuadraticAdjoinHelpers

/-! ### Example 3.3: Coordinate trace isomorphism on $\mathbb{F}_9 / \mathbb{F}_3$ -/

section Example33

/-- The Conway polynomial $x^2 + 2x + 2 \in \mathbb{F}_3[x]$ defining $\mathbb{F}_9$. -/
noncomputable def f9Poly : Polynomial (ZMod 3) := X ^ 2 + 2 * X + 2

/-- Defining equation for `f9Poly`. -/
theorem f9Poly_def : f9Poly = X ^ 2 + 2 * X + 2 := by unfold f9Poly; rfl

/-- `f9Poly` has degree $2$. -/
theorem natDegree_f9Poly : f9Poly.natDegree = 2 := by
  rw [f9Poly_def]; compute_degree!

/-- `f9Poly` is monic. -/
theorem f9Poly_monic : f9Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_f9Poly, f9Poly_def]; compute_degree!

/-- `f9Poly` is irreducible over $\mathbb{F}_3$. -/
theorem f9Poly_irreducible : Irreducible f9Poly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [natDegree_f9Poly]
  · intro x hx
    rw [f9Poly_def, Polynomial.IsRoot.def] at hx
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_ofNat] at hx
    fin_cases x <;> revert hx <;> decide

/-- Irreducibility fact for `f9Poly`, providing `Field (AdjoinRoot f9Poly)`. -/
instance instFactIrreducibleF9Poly : Fact (Irreducible f9Poly) := ⟨f9Poly_irreducible⟩

/-- The finite field $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 2x + 2)$. -/
abbrev F9 : Type := AdjoinRoot f9Poly

/-- Characteristic $3$ instance on $\mathbb{F}_9$. -/
noncomputable instance instCharPF9 : CharP F9 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) F9).injective 3

/-- Finite type instance on $\mathbb{F}_9$ via its $\mathbb{F}_3$-power basis. -/
noncomputable instance instFintypeF9 : Fintype F9 := quadAdjoinFintype f9Poly_monic

/-- $[\mathbb{F}_9 : \mathbb{F}_3] = 2$. -/
theorem finrank_F9 : Module.finrank (ZMod 3) F9 = 2 :=
  quadAdjoin_finrank f9Poly_monic natDegree_f9Poly

/-- $|\mathbb{F}_9| = 9$. -/
theorem card_F9 : Fintype.card F9 = 9 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := F9), finrank_F9]; norm_num

/-- The primitive root $\beta = \bar{x} \in \mathbb{F}_9$. -/
noncomputable def beta9 : F9 := AdjoinRoot.root f9Poly

/-- $\beta^2 = \beta + 1$ in $\mathbb{F}_9$. -/
theorem beta9_sq : beta9 ^ 2 = beta9 + 1 := by
  have hroot0 : aeval (AdjoinRoot.root f9Poly) f9Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot : aeval beta9 (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]) = 0 := by
    rw [← f9Poly_def]; exact hroot0
  simp only [map_add, map_pow, aeval_X, map_mul, map_ofNat] at hroot
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination hroot - (beta9 + 1) * h3

/-- $\beta^3 = 2\beta + 1$ in $\mathbb{F}_9$. -/
theorem beta9_pow_three : beta9 ^ 3 = 2 * beta9 + 1 := by linear_combination (beta9 + 1) * beta9_sq

/-- $\beta^4 = 2$ in $\mathbb{F}_9$. -/
theorem beta9_pow_four : beta9 ^ 4 = 2 := by
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination beta9 * beta9_pow_three + 2 * beta9_sq + beta9 * h3

/-- $\beta^5 = 2\beta$ in $\mathbb{F}_9$. -/
theorem beta9_pow_five : beta9 ^ 5 = 2 * beta9 := by linear_combination beta9 * beta9_pow_four

/-- $\beta^6 = 2\beta + 2$ in $\mathbb{F}_9$. -/
theorem beta9_pow_six : beta9 ^ 6 = 2 * beta9 + 2 := by
  linear_combination beta9 ^ 2 * beta9_pow_four + 2 * beta9_sq

/-- $\beta^7 = \beta + 2$ in $\mathbb{F}_9$. -/
theorem beta9_pow_seven : beta9 ^ 7 = beta9 + 2 := by
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination beta9 ^ 3 * beta9_pow_four + 2 * beta9_pow_three + beta9 * h3

/-- $\beta^8 = 1$ in $\mathbb{F}_9$. -/
theorem beta9_pow_eight : beta9 ^ 8 = 1 := by
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination (beta9 ^ 4 + 2) * beta9_pow_four + h3

private lemma linear_rep_beta9_eq_iff {a₁ b₁ a₂ b₂ : ZMod 3} :
    algebraMap (ZMod 3) F9 a₁ + algebraMap (ZMod 3) F9 b₁ * beta9 =
      algebraMap (ZMod 3) F9 a₂ + algebraMap (ZMod 3) F9 b₂ * beta9 ↔
      a₁ = a₂ ∧ b₁ = b₂ :=
  quadAdjoin_linear_rep_eq_iff f9Poly_monic natDegree_f9Poly

private lemma beta9_pow_ne_one_of_lt {r : ℕ} (hr0 : 0 < r) (hr8 : r < 8) : beta9 ^ r ≠ 1 := by
  have h2 : algebraMap (ZMod 3) F9 2 = (2 : F9) := map_ofNat (algebraMap (ZMod 3) F9) 2
  have hneq : ∀ a b : ZMod 3, (a, b) ≠ (1, 0) →
      algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 b * beta9 ≠ 1 := by
    intro a b hab h
    have h' : algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 b * beta9 =
        algebraMap (ZMod 3) F9 1 + algebraMap (ZMod 3) F9 0 * beta9 := by
      simp only [map_one, map_zero, zero_mul, add_zero]; exact h
    obtain ⟨ha, hb⟩ := linear_rep_beta9_eq_iff.mp h'
    exact hab (Prod.ext ha hb)
  interval_cases r
  · rw [pow_one]; simpa using hneq 0 1 (by decide)
  · rw [beta9_sq, add_comm]; simpa using hneq 1 1 (by decide)
  · rw [beta9_pow_three, add_comm, ← h2]; simpa using hneq 1 2 (by decide)
  · rw [beta9_pow_four, ← h2]; simpa using hneq 2 0 (by decide)
  · rw [beta9_pow_five, ← h2]; simpa using hneq 0 2 (by decide)
  · rw [beta9_pow_six, add_comm, ← h2]; simpa using hneq 2 2 (by decide)
  · rw [beta9_pow_seven, add_comm, ← h2]; simpa using hneq 2 1 (by decide)

/-- $\beta$ is a primitive element of $\mathbb{F}_9$ (order $8$). -/
theorem isPrimitiveRoot_beta9 : IsPrimitiveRoot beta9 8 := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨beta9_pow_eight, fun l hl ↦ ?_⟩
  have hmod : beta9 ^ (l % 8) = 1 := by
    have hdiv : 8 * (l / 8) + l % 8 = l := Nat.div_add_mod l 8
    rw [← hdiv, pow_add, pow_mul, beta9_pow_eight, one_pow, one_mul] at hl; exact hl
  have hr0 : l % 8 = 0 := by
    by_contra hne
    exact beta9_pow_ne_one_of_lt (Nat.pos_of_ne_zero hne) (Nat.mod_lt l (by omega)) hmod
  exact Nat.dvd_of_mod_eq_zero hr0

/-- $\beta$ is a primitive $(|\mathbb{F}_9| - 1)$-th root of unity. -/
theorem isPrimitiveRoot_beta9_card : IsPrimitiveRoot beta9 (Fintype.card F9 - 1) := by
  rw [card_F9]; exact isPrimitiveRoot_beta9

/-- Conjugation on $\mathbb{F}_9$ acts on $\beta$ as $\bar{\beta} = \beta^3$. -/
theorem conj_beta9 : conj (ZMod 3) F9 beta9 = beta9 ^ 3 := by rw [conj_apply, ZMod.card]

private lemma trace_F9_eq_of_formula {x : F9} {t : ZMod 3}
    (h : x + x ^ 3 = algebraMap (ZMod 3) F9 t) :
    Algebra.trace (ZMod 3) F9 x = t := by
  apply (algebraMap (ZMod 3) F9).injective
  rw [algebraMap_trace finrank_F9, conj_apply, ZMod.card, h]

private lemma trace_F9_one : Algebra.trace (ZMod 3) F9 1 = 2 := by
  apply trace_F9_eq_of_formula; rw [map_ofNat]; norm_num

private lemma trace_F9_beta9 : Algebra.trace (ZMod 3) F9 beta9 = 1 := by
  apply trace_F9_eq_of_formula
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  rw [map_one]; linear_combination beta9_pow_three + beta9 * h3

private lemma trace_F9_beta9_sq : Algebra.trace (ZMod 3) F9 (beta9 ^ 2) = 0 := by
  apply trace_F9_eq_of_formula
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  rw [show (beta9 ^ 2) ^ 3 = beta9 ^ 6 by ring, map_zero]
  linear_combination beta9_sq + beta9_pow_six + (beta9 + 1) * h3

private lemma trace_F9_beta9_pow_three : Algebra.trace (ZMod 3) F9 (beta9 ^ 3) = 1 := by
  rw [← conj_beta9, trace_conj finrank_F9, trace_F9_beta9]

private lemma trace_F9_beta9_pow_four : Algebra.trace (ZMod 3) F9 (beta9 ^ 4) = 1 := by
  have h2 : beta9 ^ 4 = (2 : ZMod 3) • (1 : F9) := by
    rw [beta9_pow_four, Algebra.smul_def, mul_one, map_ofNat]
  rw [h2, map_smul, trace_F9_one]; decide

private lemma trace_F9_beta9_pow_five : Algebra.trace (ZMod 3) F9 (beta9 ^ 5) = 2 := by
  have h5 : beta9 ^ 5 = (2 : ZMod 3) • beta9 := by rw [beta9_pow_five, Algebra.smul_def, map_ofNat]
  rw [h5, map_smul, trace_F9_beta9]; decide

private lemma trace_F9_beta9_pow_six : Algebra.trace (ZMod 3) F9 (beta9 ^ 6) = 0 := by
  have h6 : beta9 ^ 6 = (2 : ZMod 3) • (beta9 ^ 2) := by
    rw [beta9_pow_six, beta9_sq, Algebra.smul_def, map_ofNat]; ring
  rw [h6, map_smul, trace_F9_beta9_sq]; decide

private lemma trace_F9_beta9_pow_seven : Algebra.trace (ZMod 3) F9 (beta9 ^ 7) = 2 := by
  have h7 : beta9 ^ 7 = (2 : ZMod 3) • (beta9 ^ 3) := by
    rw [Algebra.smul_def, map_ofNat]
    have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    linear_combination beta9_pow_seven - 2 * beta9_pow_three - beta9 * h3
  rw [h7, map_smul, trace_F9_beta9_pow_three]; decide

/-- Example 3.3: Explicit evaluation of $\varphi_\beta : \mathbb{F}_9 \to \mathbb{F}_3^2$ on all $9$
elements of $\mathbb{F}_9$ (`Template-AIMS_Mathematics.tex`, lines 269–288). -/
theorem example33_traceCoordEquiv_values :
    let φ := traceCoordEquiv finrank_F9 isPrimitiveRoot_beta9_card
    φ 0 = (0, 0) ∧ φ 1 = (1, 1) ∧ φ beta9 = (0, 1) ∧ φ (beta9 ^ 2) = (1, 2) ∧
    φ (beta9 ^ 3) = (1, 0) ∧ φ (beta9 ^ 4) = (2, 2) ∧ φ (beta9 ^ 5) = (0, 2) ∧
    φ (beta9 ^ 6) = (2, 1) ∧ φ (beta9 ^ 7) = (2, 0) := by
  intro φ
  have hφ : ∀ α : F9, φ α =
      (Algebra.trace (ZMod 3) F9 (beta9 * α), Algebra.trace (ZMod 3) F9 (beta9 ^ 3 * α)) :=
    fun α ↦ by simp only [φ, traceCoordEquiv_apply, conj_beta9]
  refine ⟨by simp [hφ], by rw [hφ, mul_one, mul_one, trace_F9_beta9, trace_F9_beta9_pow_three],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ, show beta9 * beta9 = beta9 ^ 2 by ring, show beta9 ^ 3 * beta9 = beta9 ^ 4 by ring,
      trace_F9_beta9_sq, trace_F9_beta9_pow_four]
  · rw [hφ, show beta9 * beta9 ^ 2 = beta9 ^ 3 by ring,
      show beta9 ^ 3 * beta9 ^ 2 = beta9 ^ 5 by ring,
      trace_F9_beta9_pow_three, trace_F9_beta9_pow_five]
  · rw [hφ, show beta9 * beta9 ^ 3 = beta9 ^ 4 by ring,
      show beta9 ^ 3 * beta9 ^ 3 = beta9 ^ 6 by ring,
      trace_F9_beta9_pow_four, trace_F9_beta9_pow_six]
  · rw [hφ, show beta9 * beta9 ^ 4 = beta9 ^ 5 by ring,
      show beta9 ^ 3 * beta9 ^ 4 = beta9 ^ 7 by ring,
      trace_F9_beta9_pow_five, trace_F9_beta9_pow_seven]
  · rw [hφ, show beta9 * beta9 ^ 5 = beta9 ^ 6 by ring,
      show beta9 ^ 3 * beta9 ^ 5 = beta9 ^ 8 by ring, beta9_pow_eight,
      trace_F9_beta9_pow_six, trace_F9_one]
  · rw [hφ, show beta9 * beta9 ^ 6 = beta9 ^ 7 by ring,
      show beta9 ^ 3 * beta9 ^ 6 = beta9 * beta9 ^ 8 by ring, beta9_pow_eight, mul_one,
      trace_F9_beta9_pow_seven, trace_F9_beta9]
  · rw [hφ, show beta9 * beta9 ^ 7 = beta9 ^ 8 by ring,
      show beta9 ^ 3 * beta9 ^ 7 = beta9 ^ 2 * beta9 ^ 8 by ring, beta9_pow_eight, mul_one,
      trace_F9_one, trace_F9_beta9_sq]

/-- Example 3.3: Explicit inverse coefficients $(\beta - \beta^5)^{-1} = \beta^3$ and
$\beta^2(\beta - \beta^5)^{-1} = \beta^5$ (`Template-AIMS_Mathematics.tex`, lines 289–292). -/
theorem example33_inv_coeffs :
    (beta9 - beta9 ^ 5)⁻¹ = beta9 ^ 3 ∧ beta9 ^ 2 * (beta9 - beta9 ^ 5)⁻¹ = beta9 ^ 5 := by
  have hinv : (beta9 - beta9 ^ 5)⁻¹ = beta9 ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    linear_combination -beta9 ^ 3 * beta9_pow_five - beta9_pow_four - h3
  exact ⟨hinv, by rw [hinv]; ring⟩

end Example33

/-! ### Supplementary (`v1`, omitted in `v3`): $9$-ary additive conjucyclic code of length $3$ -/

section Example316

/-- First generator $(2, 1, 0) \in \mathbb{F}_9^3$ (earlier preprint supplementary example). -/
noncomputable def example316Gen₁ : Fin 3 → F9 := ![2, 1, 0]

/-- Second generator $(0, 2, 1) \in \mathbb{F}_9^3$ (earlier preprint supplementary example). -/
noncomputable def example316Gen₂ : Fin 3 → F9 := ![0, 2, 1]

/-- Third generator $(\beta^2, \beta^6, \beta^2) \in \mathbb{F}_9^3$
(earlier preprint supplementary example). -/
noncomputable def example316Gen₃ : Fin 3 → F9 := ![beta9 ^ 2, beta9 ^ 6, beta9 ^ 2]

/-- The $9$-ary additive conjucyclic code $\mathscr{C} \le \mathbb{F}_9^3$ generated over
$\mathbb{F}_3$ by $\{(2, 1, 0), (0, 2, 1), (\beta^2, \beta^6, \beta^2)\}$
(earlier preprint supplementary example). -/
noncomputable def example316Code : Submodule (ZMod 3) (Fin 3 → F9) :=
  Submodule.span (ZMod 3) {example316Gen₁, example316Gen₂, example316Gen₃}

private lemma conj_beta9_sq : conj (ZMod 3) F9 (beta9 ^ 2) = beta9 ^ 6 := by
  rw [conj_apply, ZMod.card]; ring

private lemma two_mul_beta9_sq : (2 : F9) * beta9 ^ 2 = beta9 ^ 6 := by
  rw [beta9_sq, beta9_pow_six]; ring

private lemma two_mul_beta9_pow_six : (2 : F9) * beta9 ^ 6 = beta9 ^ 2 := by
  rw [beta9_pow_six, beta9_sq]
  have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination (beta9 + 1) * h3

/-- Supplementary example (earlier preprint): $\mathscr{C}$ is an $\mathbb{F}_3$-linear
conjucyclic code. -/
theorem isConjucyclicCode_example316Code : IsConjucyclicCode example316Code := by
  rw [isConjucyclicCode_iff_map_le, example316Code, Submodule.map_span_le]
  rintro _ (rfl | rfl | rfl)
  · have h1 : conjucyclicShift (ZMod 3) F9 3 example316Gen₁ = example316Gen₂ := by
      ext ⟨i, hi⟩; interval_cases i
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₁ 0 = example316Gen₂ 0
        rw [conjucyclicShift_apply_zero]; simp [Fin.last, example316Gen₁, example316Gen₂]
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₁ (Fin.succ 0) =
          example316Gen₂ (Fin.succ 0)
        rw [conjucyclicShift_apply_succ]; simp [example316Gen₁, example316Gen₂]
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₁ (Fin.succ 1) =
          example316Gen₂ (Fin.succ 1)
        rw [conjucyclicShift_apply_succ]; simp [example316Gen₁, example316Gen₂]
    exact h1 ▸ Submodule.subset_span (by simp)
  · have h2 : conjucyclicShift (ZMod 3) F9 3 example316Gen₂ =
        (2 : ZMod 3) • example316Gen₁ + (2 : ZMod 3) • example316Gen₂ := by
      ext ⟨i, hi⟩; have h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3; interval_cases i
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₂ 0 =
          ((2 : ZMod 3) • example316Gen₁ + (2 : ZMod 3) • example316Gen₂) 0
        rw [conjucyclicShift_apply_zero]
        simp [Fin.last, example316Gen₁, example316Gen₂, Algebra.smul_def, map_ofNat]
        linear_combination -h3
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₂ (Fin.succ 0) =
          ((2 : ZMod 3) • example316Gen₁ + (2 : ZMod 3) • example316Gen₂) (Fin.succ 0)
        rw [conjucyclicShift_apply_succ]
        simp [example316Gen₁, example316Gen₂, Algebra.smul_def, map_ofNat]
        linear_combination -2 * h3
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₂ (Fin.succ 1) =
          ((2 : ZMod 3) • example316Gen₁ + (2 : ZMod 3) • example316Gen₂) (Fin.succ 1)
        rw [conjucyclicShift_apply_succ]
        simp [example316Gen₁, example316Gen₂, Algebra.smul_def, map_ofNat]
    rw [h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · have h3g : conjucyclicShift (ZMod 3) F9 3 example316Gen₃ =
        (2 : ZMod 3) • example316Gen₃ := by
      ext ⟨i, hi⟩; interval_cases i
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₃ 0 =
          ((2 : ZMod 3) • example316Gen₃) 0
        rw [conjucyclicShift_apply_zero]
        simp [Fin.last, example316Gen₃, Algebra.smul_def, map_ofNat, two_mul_beta9_sq]; ring
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₃ (Fin.succ 0) =
          ((2 : ZMod 3) • example316Gen₃) (Fin.succ 0)
        rw [conjucyclicShift_apply_succ]
        simp [example316Gen₃, Algebra.smul_def, map_ofNat, two_mul_beta9_pow_six]
      · change conjucyclicShift (ZMod 3) F9 3 example316Gen₃ (Fin.succ 1) =
          ((2 : ZMod 3) • example316Gen₃) (Fin.succ 1)
        rw [conjucyclicShift_apply_succ]
        simp [example316Gen₃, Algebra.smul_def, map_ofNat, two_mul_beta9_sq]
    exact h3g ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma linearIndependent_example316Gens :
    LinearIndependent (ZMod 3) ![example316Gen₁, example316Gen₂, example316Gen₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  have h0 : algebraMap (ZMod 3) F9 (c 0) * 2 + algebraMap (ZMod 3) F9 (c 2) * beta9 ^ 2 = 0 := by
    have h0' := congrFun hc 0
    simpa [example316Gen₁, example316Gen₂, example316Gen₃, Algebra.smul_def, map_ofNat] using h0'
  have h2 : algebraMap (ZMod 3) F9 (c 1) + algebraMap (ZMod 3) F9 (c 2) * beta9 ^ 2 = 0 := by
    have h2' := congrFun hc 2
    simpa [example316Gen₁, example316Gen₂, example316Gen₃, Algebra.smul_def, map_ofNat] using h2'
  have hc2 : c 2 = 0 := by
    have h0' : algebraMap (ZMod 3) F9 (2 * c 0 + c 2) + algebraMap (ZMod 3) F9 (c 2) * beta9 =
        algebraMap (ZMod 3) F9 0 + algebraMap (ZMod 3) F9 0 * beta9 := by
      simp only [map_add, map_mul, map_ofNat, map_zero, zero_mul, add_zero]
      rw [beta9_sq] at h0; linear_combination h0
    exact (linear_rep_beta9_eq_iff.mp h0').2
  intro i; fin_cases i
  · rw [hc2, map_zero, zero_mul, add_zero] at h0
    have h2c0 : c 0 * (2 : ZMod 3) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 3) F9) 2, ← map_mul] at h0
      exact (algebraMap (ZMod 3) F9).injective (h0.trans (map_zero _).symm)
    exact (mul_eq_zero.mp h2c0).resolve_right (by decide)
  · rw [hc2, map_zero, zero_mul, add_zero] at h2
    exact (algebraMap (ZMod 3) F9).injective (h2.trans (map_zero _).symm)
  · exact hc2

/-- Supplementary example (earlier preprint): $\dim_{\mathbb{F}_3}(\mathscr{C}) = 3$. -/
theorem finrank_example316Code : Module.finrank (ZMod 3) example316Code = 3 := by
  have hrange : Set.range ![example316Gen₁, example316Gen₂, example316Gen₃] =
      {example316Gen₁, example316Gen₂, example316Gen₃} := by ext x; simp; tauto
  rw [example316Code, ← hrange, finrank_span_eq_card linearIndependent_example316Gens,
    Fintype.card_fin]

/-- Supplementary example (earlier preprint): $|\mathscr{C}| = 27$. -/
theorem card_example316Code : @Fintype.card example316Code (submoduleFintype _) = 27 := by
  rw [@Module.card_eq_pow_finrank (ZMod 3) example316Code _ _ _ _ (submoduleFintype _),
    finrank_example316Code]
  norm_num

/-- Supplementary example (earlier preprint): $\mathcal{H}(\mathscr{C})$ is the ternary
cyclic code spanned by $\{(2, 1, 0), (0, 2, 1)\}$. -/
theorem largestSubfieldCyclicSubcode_example316Code_eq_span :
    largestSubfieldCyclicSubcode example316Code =
      Submodule.span (ZMod 3) {![(2 : ZMod 3), 1, 0], ![(0 : ZMod 3), 2, 1]} := by
  apply le_antisymm
  · intro u hu
    rw [mem_largestSubfieldCyclicSubcode, example316Code, Submodule.mem_span_insert] at hu
    rcases hu with ⟨c₀, v₁, hv₁, huc₀⟩
    rw [Submodule.mem_span_insert] at hv₁; rcases hv₁ with ⟨c₁, v₂, hv₂, hv₁c₁⟩
    rw [Submodule.mem_span_singleton] at hv₂; rcases hv₂ with ⟨c₂, rfl⟩
    have h0 : algebraMap (ZMod 3) F9 (u 0) =
        algebraMap (ZMod 3) F9 c₀ * 2 + algebraMap (ZMod 3) F9 c₂ * beta9 ^ 2 := by
      have h0' := congrFun huc₀ 0
      simpa [hv₁c₁, example316Gen₁, example316Gen₂, example316Gen₃, Algebra.smul_def, map_ofNat]
        using h0'
    have hc2 : c₂ = 0 := by
      have h0' : algebraMap (ZMod 3) F9 (u 0) + algebraMap (ZMod 3) F9 0 * beta9 =
          algebraMap (ZMod 3) F9 (2 * c₀ + c₂) + algebraMap (ZMod 3) F9 c₂ * beta9 := by
        simp only [map_zero, zero_mul, add_zero, map_add, map_mul, map_ofNat]
        rw [beta9_sq] at h0; linear_combination h0
      exact (linear_rep_beta9_eq_iff.mp h0').2.symm
    have hu_eq : u = c₀ • ![(2 : ZMod 3), 1, 0] + c₁ • ![(0 : ZMod 3), 2, 1] := by
      ext i; apply (algebraMap (ZMod 3) F9).injective
      have hi := congrFun huc₀ i
      simp only [hv₁c₁, hc2, Pi.add_apply, example316Gen₁, example316Gen₂, Algebra.smul_def,
        map_add] at hi ⊢
      fin_cases i <;> simpa [map_ofNat] using hi
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, mem_largestSubfieldCyclicSubcode,
        show (fun i : Fin 3 ↦ algebraMap (ZMod 3) F9 (![(2 : ZMod 3), 1, 0] i)) =
          example316Gen₁ by ext i; fin_cases i <;> simp [example316Gen₁, map_ofNat]]
      exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, mem_largestSubfieldCyclicSubcode,
        show (fun i : Fin 3 ↦ algebraMap (ZMod 3) F9 (![(0 : ZMod 3), 2, 1] i)) =
          example316Gen₂ by ext i; fin_cases i <;> simp [example316Gen₂, map_ofNat]]
      exact Submodule.subset_span (by simp)

/-- Supplementary example (earlier preprint):
$\dim_{\mathbb{F}_3}(\mathcal{H}(\mathscr{C})) = 2$ and $|\mathcal{H}(\mathscr{C})| = 9$. -/
theorem finrank_and_card_largestSubfieldCyclicSubcode_example316Code :
    Module.finrank (ZMod 3) (largestSubfieldCyclicSubcode example316Code) = 2 ∧
      @Fintype.card (largestSubfieldCyclicSubcode example316Code) (submoduleFintype _) = 9 := by
  have hli : LinearIndependent (ZMod 3)
      ![(![(2 : ZMod 3), 1, 0] : Fin 3 → ZMod 3), ![(0 : ZMod 3), 2, 1]] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    intro i; fin_cases i
    · have h0 : c 0 * 2 = 0 := by simpa using congrFun hc 0
      exact (mul_eq_zero.mp h0).resolve_right (by decide)
    · simpa using congrFun hc 2
  have hrange : Set.range ![(![(2 : ZMod 3), 1, 0] : Fin 3 → ZMod 3), ![(0 : ZMod 3), 2, 1]] =
      {![(2 : ZMod 3), 1, 0], ![(0 : ZMod 3), 2, 1]} := by ext x; simp; tauto
  have hdim : Module.finrank (ZMod 3) (largestSubfieldCyclicSubcode example316Code) = 2 := by
    rw [largestSubfieldCyclicSubcode_example316Code_eq_span, ← hrange, finrank_span_eq_card hli,
      Fintype.card_fin]
  refine ⟨hdim, ?_⟩
  rw [@Module.card_eq_pow_finrank (ZMod 3) _ _ _ _ _ (submoduleFintype _), hdim]; norm_num

/-- Supplementary example (earlier preprint): explicit $9$-element listing of
$\mathcal{H}(\mathscr{C})$. -/
theorem mem_largestSubfieldCyclicSubcode_example316Code_iff (u : Fin 3 → ZMod 3) :
    u ∈ largestSubfieldCyclicSubcode example316Code ↔
      u ∈ ({![0, 0, 0], ![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 1, 1],
        ![1, 2, 0], ![2, 0, 1], ![2, 1, 0], ![2, 2, 2]} : Set (Fin 3 → ZMod 3)) := by
  rw [largestSubfieldCyclicSubcode_example316Code_eq_span, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;>
      repeat (first | exact Or.inl (by decide) | apply Or.inr | exact (by decide))
  · intro hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, 0, by decide⟩ | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩ |
        exact ⟨1, 0, by decide⟩ | exact ⟨1, 1, by decide⟩ | exact ⟨1, 2, by decide⟩ |
        exact ⟨2, 0, by decide⟩ | exact ⟨2, 1, by decide⟩ | exact ⟨2, 2, by decide⟩

end Example316

/-! ### Supplementary (`v1`, omitted in `v3`): Char-$2$ cyclic code $\langle x + 1 \rangle$ -/

section Example317

/-- The $q$-ary cyclic code $\mathscr{D} = \langle x + 1 \rangle$ of length $2n$. -/
noncomputable def example317CyclicCode (Fq : Type*) [Field Fq] (n : ℕ) :
    LinearCode Fq (Fin (2 * n)) :=
  cyclicCodeOfGenPoly (2 * n) (X + 1)

/-- The additive conjucyclic code $\mathscr{C} = \Psi_\beta^{-1}(\mathscr{D})$
(earlier preprint supplementary example). -/
noncomputable def example317Code {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) :
    Submodule Fq (Fin n → Fq2) :=
  (example317CyclicCode Fq n).map (traceFlatEquiv hq2 hβ n).symm.toLinearMap

private lemma allOnesPoly_mul_X_add_one {Fq : Type*} [Field Fq] [CharP Fq 2] (m : ℕ) :
    (∑ i ∈ Finset.range m, (X : Polynomial Fq) ^ i) * (X + 1) = X ^ m - 1 := by
  rw [show (X + 1 : Polynomial Fq) = X - 1 by rw [sub_eq_add_neg, CharTwo.neg_eq]]
  exact geom_sum_mul X m

private lemma reverse_allOnesPoly {Fq : Type*} [Field Fq] {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range m, (X : Polynomial Fq) ^ i).reverse =
      ∑ i ∈ Finset.range m, X ^ i := by
  set h : Polynomial Fq := ∑ i ∈ Finset.range m, X ^ i
  have hcoeff : ∀ k : ℕ, h.coeff k = if k < m then 1 else 0 := fun k ↦ by simp [h, coeff_X_pow]
  have hdeg : h.natDegree = m - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hcoeff, ite_eq_right_iff.mpr (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff, ite_eq_left_iff.mpr (by omega)]; exact one_ne_zero
  ext k; rw [Polynomial.coeff_reverse, hdeg, hcoeff]
  by_cases hk : k ≤ m - 1
  · rw [Polynomial.revAt_le hk, hcoeff, ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
  · have hrev : Polynomial.revAt (m - 1) k = k := ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
    rw [hrev, hcoeff, ite_eq_right_iff.mpr (by omega)]

/-- Supplementary example (earlier preprint, Part 1): In characteristic $2$, the Euclidean dual
of $\mathscr{D} = \langle x + 1 \rangle$ of length $2n$ is
$\mathscr{D}^{\perp_e} = \langle 1 + x + \cdots + x^{2n-1} \rangle$. -/
theorem example317_euclideanDual {Fq : Type*} [Field Fq] (hchar : ringChar Fq = 2)
    {n : ℕ} (hn : 0 < n) :
    Submodule.euclideanDual (example317CyclicCode Fq n) =
      cyclicCodeOfGenPoly (2 * n) (∑ i ∈ Finset.range (2 * n), X ^ i) := by
  have : CharP Fq 2 := ringChar.of_eq hchar
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [example317CyclicCode,
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (allOnesPoly_mul_X_add_one (2 * n)),
    reverse_allOnesPoly (by omega)]

/-- Supplementary example (earlier preprint, Part 2): In characteristic $2$,
$\mathcal{H}(\mathscr{C}) = \mathbb{F}_q^n$. -/
theorem example317_largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    (hchar : ringChar Fq = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} (hn : 0 < n) :
    largestSubfieldCyclicSubcode (example317Code hq2 hβ n) = ⊤ := by
  have : CharP Fq 2 := ringChar.of_eq hchar
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdvd : (X + 1 : Polynomial Fq) ∣ X ^ (2 * n) - 1 :=
    ⟨∑ i ∈ Finset.range (2 * n), (X : Polynomial Fq) ^ i,
      by rw [mul_comm (X + 1)]; exact (allOnesPoly_mul_X_add_one (Fq := Fq) (2 * n)).symm⟩
  have hC_cyc : IsConjucyclicCode (example317Code hq2 hβ n) := by
    rw [isConjucyclicCode_iff_isCyclicCode hq2 hβ]
    have hmap : (example317Code hq2 hβ n).map (traceFlatEquiv hq2 hβ n).toLinearMap =
        example317CyclicCode Fq n := by ext w; simp [example317Code]
    rw [hmap]; exact isCyclicCode_cyclicCodeOfGenPoly hdvd
  have hH_cyc : IsCyclicCode (largestSubfieldCyclicSubcode (example317Code hq2 hβ n)) :=
    isCyclicCode_largestSubfieldCyclicSubcode hC_cyc
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  let iₙ : Fin (2 * n) := ⟨n, by omega⟩
  let v : Fin (2 * n) → Fq := Pi.single i₀ 1 + Pi.single iₙ 1
  have hv_mem : v ∈ example317CyclicCode Fq n := by
    rw [example317CyclicCode, mem_cyclicCodeOfGenPoly]
    change (X + 1 : Polynomial Fq) ∣ ∑ i : Fin (2 * n), Polynomial.monomial (i : ℕ) (v i)
    have h0 : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
    rw [Finset.sum_eq_add i₀ iₙ h0
      (fun j _ hne ↦ by simp [v, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2])
      (fun h ↦ absurd (Finset.mem_univ i₀) h) (fun h ↦ absurd (Finset.mem_univ iₙ) h)]
    simp only [v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0,
      Pi.single_eq_of_ne h0.symm, add_zero, zero_add, i₀, iₙ]
    rw [show (X + 1 : Polynomial Fq) = X - 1 by rw [sub_eq_add_neg, CharTwo.neg_eq],
      ← map_one C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [CharTwo.add_self_eq_zero]
  let t : Fq := Algebra.trace Fq Fq2 β
  have ht0 : t ≠ 0 := trace_primitive_ne_zero hq2 hβ
  let u₀ : Fin n → Fq := Pi.single ⟨0, hn⟩ t⁻¹
  have hpsi_u₀ : traceFlatEquiv hq2 hβ n (fun i ↦ algebraMap Fq Fq2 (u₀ i)) = v := by
    have h0 : i₀ ≠ iₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
    have hvi0 : v i₀ = 1 := by
      dsimp only [v, Pi.add_apply]; rw [Pi.single_eq_same, Pi.single_eq_of_ne h0, add_zero]
    have hvin : v iₙ = 1 := by
      dsimp only [v, Pi.add_apply]; rw [Pi.single_eq_of_ne h0.symm, Pi.single_eq_same, zero_add]
    ext ⟨k, hk⟩
    by_cases hkn : k < n
    · have hkidx : (⟨k, hk⟩ : Fin (2 * n)) = ⟨(⟨k, hkn⟩ : Fin n), by omega⟩ := rfl
      rw [hkidx, traceFlatEquiv_apply_left, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
      by_cases hk0 : k = 0
      · subst hk0
        have hidx0 : (⟨0, hk⟩ : Fin (2 * n)) = i₀ := rfl
        rw [hidx0, hvi0]
        simp only [u₀, Pi.single_eq_same]
        exact inv_mul_cancel₀ ht0
      · simp [u₀, v, i₀, iₙ, Fin.ext_iff, hk0, show k ≠ n by omega]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = n + j := ⟨k - n, by omega⟩
      have hjn : j < n := by omega
      have hkidx : (⟨n + j, hk⟩ : Fin (2 * n)) = ⟨n + (⟨j, hjn⟩ : Fin n), by omega⟩ := rfl
      rw [hkidx, traceFlatEquiv_apply_right, mul_comm, ← Algebra.smul_def, map_smul,
        smul_eq_mul, trace_conj hq2]
      by_cases hj0 : j = 0
      · subst hj0
        have hidxn : (⟨n + 0, hk⟩ : Fin (2 * n)) = iₙ := by ext; simp [iₙ]
        rw [hidxn, hvin]
        simp only [u₀, Pi.single_eq_same]
        exact inv_mul_cancel₀ ht0
      · simp [u₀, v, i₀, iₙ, Fin.ext_iff, hj0]
  have he₀_mem : (Pi.single ⟨0, hn⟩ (1 : Fq)) ∈
      largestSubfieldCyclicSubcode (example317Code hq2 hβ n) := by
    have hu₀ : u₀ ∈ largestSubfieldCyclicSubcode (example317Code hq2 hβ n) := by
      rw [mem_largestSubfieldCyclicSubcode, example317Code, Submodule.mem_map]
      exact ⟨v, hv_mem, hpsi_u₀ ▸ (traceFlatEquiv hq2 hβ n).symm_apply_apply _⟩
    have hsmul : t • u₀ = Pi.single ⟨0, hn⟩ (1 : Fq) := by
      ext i; by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [u₀, mul_inv_cancel₀ ht0]
      · have hi0 : i ≠ 0 := hi
        simp [u₀, hi0]
    exact hsmul ▸ (largestSubfieldCyclicSubcode (example317Code hq2 hβ n)).smul_mem t hu₀
  have he_all : ∀ k : ℕ, (hk : k < n) →
      (Pi.single ⟨k, hk⟩ (1 : Fq)) ∈ largestSubfieldCyclicSubcode (example317Code hq2 hβ n) := by
    intro k; induction k with
    | zero => intro hk; exact he₀_mem
    | succ m ih =>
      intro hm; have hshift := hH_cyc _ (ih (by omega))
      have heq : cyclicShift Fq n (Pi.single ⟨m, by omega⟩ (1 : Fq)) =
          Pi.single ⟨m + 1, hm⟩ (1 : Fq) := by
        ext ⟨j, hj⟩; rw [cyclicShift_apply]
        by_cases hj0 : j = 0
        · subst hj0
          have hsymm : (cyclicShiftPerm n).symm ⟨0, hj⟩ = ⟨n - 1, by omega⟩ := by
            ext; rw [cyclicShiftPerm_symm_apply_val]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          rw [hsymm]; simp [Fin.ext_iff, show n - 1 ≠ m by omega]
        · have hsymm : (cyclicShiftPerm n).symm ⟨j, hj⟩ = ⟨j - 1, by omega⟩ := by
            ext; rw [cyclicShiftPerm_symm_apply_val]; dsimp
            rw [show j + (n - 1) = (j - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsymm]; simp only [Pi.single_apply, Fin.ext_iff]
          by_cases hjm : j = m + 1
          · subst hjm; simp
          · simp [show j - 1 ≠ m by omega, hjm]
      rwa [heq] at hshift
  rw [eq_top_iff]; intro w _
  rw [show w = ∑ j : Fin n, w j • Pi.single j (1 : Fq) by ext i; simp [Pi.single_apply]]
  exact Submodule.sum_mem _ fun j _ ↦
    (largestSubfieldCyclicSubcode (example317Code hq2 hβ n)).smul_mem (w j) (he_all j.1 j.2)

end Example317

/-! ### Supplementary (`v1`, omitted in `v3`): $\langle 1 + x + \cdots + x^{2n-1} \rangle$ -/

section Example318

/-- The $q$-ary repetition cyclic code $\mathscr{D} = \langle 1 + x + \cdots + x^{2n-1} \rangle$
of length $2n$. -/
noncomputable def example318CyclicCode (Fq : Type*) [Field Fq] (n : ℕ) :
    LinearCode Fq (Fin (2 * n)) :=
  cyclicCodeOfGenPoly (2 * n) (∑ i ∈ Finset.range (2 * n), X ^ i)

/-- The additive conjucyclic code $\mathscr{C} = \Psi_\beta^{-1}(\mathscr{D})$
(earlier preprint supplementary example). -/
noncomputable def example318Code {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) :
    Submodule Fq (Fin n → Fq2) :=
  (example318CyclicCode Fq n).map (traceFlatEquiv hq2 hβ n).symm.toLinearMap

/-- Supplementary example (earlier preprint, Part 1): $\dim_{\mathbb{F}_q}(\mathscr{D}) = 1$
for $0 < n$. -/
theorem example318_finrank {Fq : Type*} [Field Fq] {n : ℕ} (hn : 0 < n) :
    Module.finrank Fq (example318CyclicCode Fq n) = 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  set h : Polynomial Fq := ∑ i ∈ Finset.range (2 * n), X ^ i
  have hdvd : h ∣ X ^ (2 * n) - 1 := ⟨X - 1, (geom_sum_mul X (2 * n)).symm⟩
  have hdeg : h.natDegree = 2 * n - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; simp [h, coeff_X_pow, show ¬ k < 2 * n by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [h, coeff_X_pow, show 2 * n - 1 < 2 * n by omega]
  rw [example318CyclicCode, finrank_cyclicCodeOfGenPoly hdvd, hdeg]; omega

/-- Supplementary example (earlier preprint, Part 2): $\mathscr{C}$ is the $1$-dimensional
$\mathbb{F}_q$-subspace spanned by
$((\beta + \bar{\beta})^{-1}, \dots, (\beta + \bar{\beta})^{-1})$. -/
theorem example318_code_eq_span {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (hn : 0 < n) :
    example318Code hq2 hβ n =
      Submodule.span Fq {fun _ : Fin n ↦ (β + conj Fq Fq2 β)⁻¹} := by
  let t : Fq := Algebra.trace Fq Fq2 β
  have ht0 : t ≠ 0 := trace_primitive_ne_zero hq2 hβ
  let w₀ : Fin n → Fq2 := fun _ ↦ (β + conj Fq Fq2 β)⁻¹
  have hw₀_eq : w₀ = fun _ ↦ algebraMap Fq Fq2 t⁻¹ := by
    ext i; simp [w₀, t, algebraMap_trace hq2]
  have hpsi_w₀ : traceFlatEquiv hq2 hβ n w₀ = fun _ : Fin (2 * n) ↦ (1 : Fq) := by
    rw [hw₀_eq]; ext ⟨k, hk⟩
    by_cases hkn : k < n
    · have hkidx : (⟨k, hk⟩ : Fin (2 * n)) = ⟨(⟨k, hkn⟩ : Fin n), by omega⟩ := rfl
      rw [hkidx, traceFlatEquiv_apply_left, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
        inv_mul_cancel₀ ht0]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = n + j := ⟨k - n, by omega⟩
      have hjn : j < n := by omega
      have hkidx : (⟨n + j, hk⟩ : Fin (2 * n)) = ⟨n + (⟨j, hjn⟩ : Fin n), by omega⟩ := rfl
      rw [hkidx, traceFlatEquiv_apply_right, mul_comm, ← Algebra.smul_def, map_smul,
        smul_eq_mul, trace_conj hq2, inv_mul_cancel₀ ht0]
  have hones_mem : (fun _ : Fin (2 * n) ↦ (1 : Fq)) ∈ example318CyclicCode Fq n := by
    rw [example318CyclicCode, mem_cyclicCodeOfGenPoly]
    change (∑ i ∈ Finset.range (2 * n), (X : Polynomial Fq) ^ i) ∣
      ∑ i : Fin (2 * n), Polynomial.monomial (i : ℕ) (1 : Fq)
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
    exact ⟨1, by rw [mul_one]; exact Fin.sum_univ_eq_sum_range (fun k ↦ (X : Polynomial Fq) ^ k) _⟩
  have hw₀_mem : w₀ ∈ example318Code hq2 hβ n := by
    rw [example318Code, Submodule.mem_map]
    exact ⟨fun _ ↦ 1, hones_mem, hpsi_w₀ ▸ (traceFlatEquiv hq2 hβ n).symm_apply_apply w₀⟩
  have hw₀_ne : w₀ ≠ 0 := fun h ↦
    primitive_add_conj_ne_zero hq2 hβ (by simpa [w₀] using congrFun h ⟨0, hn⟩)
  have hdim_code : Module.finrank Fq (example318Code hq2 hβ n) = 1 := by
    rw [example318Code, (traceFlatEquiv hq2 hβ n).symm.finrank_map_eq, example318_finrank hn]
  exact (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
    ((finrank_span_singleton hw₀_ne).trans hdim_code.symm)).symm

/-- Supplementary example (earlier preprint, Part 3): $\mathcal{H}(\mathscr{C})$ is the
$1$-dimensional $q$-ary repetition code spanned by $(1, \dots, 1)$, matching
$\dim_{\mathbb{F}_q}(\mathcal{H}(\mathscr{C})) = \dim_{\mathbb{F}_q}(\mathscr{C}) = 1$. -/
theorem example318_largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (hn : 0 < n) :
    largestSubfieldCyclicSubcode (example318Code hq2 hβ n) =
      Submodule.span Fq {fun _ : Fin n ↦ (1 : Fq)} := by
  apply le_antisymm
  · intro u hu
    rw [mem_largestSubfieldCyclicSubcode, example318_code_eq_span hq2 hβ hn,
      Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, hc⟩
    let t : Fq := Algebra.trace Fq Fq2 β
    have hu_eq : u = (c * t⁻¹) • (fun _ : Fin n ↦ (1 : Fq)) := by
      ext i; apply (algebraMap Fq Fq2).injective
      have hi := congrFun hc i
      simp only [Pi.smul_apply, Algebra.smul_def,
        show (β + conj Fq Fq2 β)⁻¹ = algebraMap Fq Fq2 t⁻¹ by simp [t, algebraMap_trace hq2],
        ← map_mul, mul_one] at hi ⊢
      exact hi.symm
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, mem_largestSubfieldCyclicSubcode,
      example318_code_eq_span hq2 hβ hn, Submodule.mem_span_singleton]
    refine ⟨Algebra.trace Fq Fq2 β, ?_⟩
    ext i; simp only [map_one, Pi.smul_apply, Algebra.smul_def, algebraMap_trace hq2 β]
    exact mul_inv_cancel₀ (primitive_add_conj_ne_zero hq2 hβ)

end Example318

/-! ### Supplementary (`v1`, omitted in `v3`): $9$-ary additive conjucyclic code of length $11$ -/

section Example49

/-- Supplementary example (earlier preprint, Part 1): Factorization of $x^{22} - 1$ into
six irreducible factors over $\mathbb{F}_3$. -/
theorem example49_factorization :
    (X ^ 22 - 1 : Polynomial (ZMod 3)) =
      (1 + X) * (2 + X) * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5) *
        (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5) *
        (1 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5) *
        (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5) := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  linear_combination -(3 + X * 12 + X ^ 2 * 32 + X ^ 3 * 76 + X ^ 4 * 152 + X ^ 5 * 265 +
    X ^ 6 * 411 + X ^ 7 * 563 + X ^ 8 * 711 + X ^ 9 * 822 + X ^ 10 * 867 + X ^ 11 * 840 +
    X ^ 12 * 737 + X ^ 13 * 594 + X ^ 14 * 438 + X ^ 15 * 293 + X ^ 16 * 179 + X ^ 17 * 97 +
    X ^ 18 * 47 + X ^ 19 * 20 + X ^ 20 * 7 + X ^ 21 * 2) * h3

/-- The degree-$10$ generator polynomial $g(x) \in \mathbb{F}_3[x]$
(earlier preprint supplementary example). -/
noncomputable def example49GenPoly : Polynomial (ZMod 3) :=
  2 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 2 * X ^ 7 +
    X ^ 8 + X ^ 9 + X ^ 10

/-- Defining equation for `example49GenPoly`. -/
theorem example49GenPoly_def :
    example49GenPoly = 2 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 +
      2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 := by unfold example49GenPoly; rfl

/-- Supplementary example (earlier preprint, Part 2): Product expansion of $g(x)$. -/
theorem example49GenPoly_eq_mul :
    (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 5) * (2 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5) =
      example49GenPoly := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  rw [example49GenPoly_def]
  linear_combination
    (X + X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8) * h3

/-- `example49GenPoly` divides $x^{22} - 1$ in $\mathbb{F}_3[x]$. -/
theorem example49GenPoly_dvd : example49GenPoly ∣ (X ^ 22 - 1 : Polynomial (ZMod 3)) := by
  refine ⟨(1 + X) * (2 + X) * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5) *
    (1 + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5), ?_⟩
  rw [← example49GenPoly_eq_mul, example49_factorization]; ring

/-- `example49GenPoly` has degree $10$. -/
theorem natDegree_example49GenPoly : example49GenPoly.natDegree = 10 := by
  rw [example49GenPoly_def]; compute_degree!

/-- The ternary cyclic code $\mathscr{D} = \langle g(x) \rangle$ of length $22$
(earlier preprint supplementary example). -/
noncomputable def example49CyclicCode : LinearCode (ZMod 3) (Fin 22) :=
  cyclicCodeOfGenPoly 22 example49GenPoly

/-- The $9$-ary additive conjucyclic code $\mathscr{C} = \Psi_\beta^{-1}(\mathscr{D})$ of
length $11$ (earlier preprint supplementary example). -/
noncomputable def example49Code : Submodule (ZMod 3) (Fin 11 → F9) :=
  example49CyclicCode.map (traceFlatEquiv finrank_F9 isPrimitiveRoot_beta9_card 11).symm.toLinearMap

/-- Supplementary example (earlier preprint, Part 3): $\mathscr{C}$ is a $9$-ary additive
conjucyclic code of length $11$ with $\dim_{\mathbb{F}_3}(\mathscr{C}) = 12$ and
$|\mathscr{C}| = 3^{12}$. -/
theorem example49Code_properties :
    IsConjucyclicCode example49Code ∧
      Module.finrank (ZMod 3) example49Code = 12 ∧
      @Fintype.card example49Code (submoduleFintype _) = 3 ^ 12 := by
  have hD_cyc : IsCyclicCode example49CyclicCode :=
    isCyclicCode_cyclicCodeOfGenPoly example49GenPoly_dvd
  have hC_cyc : IsConjucyclicCode example49Code := by
    rw [isConjucyclicCode_iff_isCyclicCode finrank_F9 isPrimitiveRoot_beta9_card]
    have hmap : example49Code.map
        (traceFlatEquiv finrank_F9 isPrimitiveRoot_beta9_card 11).toLinearMap =
        example49CyclicCode := by ext w; simp [example49Code]
    rwa [hmap]
  have hdim : Module.finrank (ZMod 3) example49Code = 12 := by
    rw [example49Code,
      (traceFlatEquiv finrank_F9 isPrimitiveRoot_beta9_card 11).symm.finrank_map_eq,
      example49CyclicCode, finrank_cyclicCodeOfGenPoly example49GenPoly_dvd,
      natDegree_example49GenPoly]
  refine ⟨hC_cyc, hdim, ?_⟩
  rw [@Module.card_eq_pow_finrank (ZMod 3) example49Code _ _ _ _ (submoduleFintype _), hdim]; simp

end Example49

/-! ### Examples 3.10 & 4.14: $16$-ary conjucyclic code and $[[11, 1, \ge d]]_4$ stabilizer code -/

section Example410

/-- The irreducible polynomial $x^2 + x + 1 \in \mathbb{F}_2[x]$ defining $\mathbb{F}_4$. -/
noncomputable def f4Poly : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- Defining equation for `f4Poly`. -/
theorem f4Poly_def : f4Poly = X ^ 2 + X + 1 := by unfold f4Poly; rfl

/-- `f4Poly` has degree $2$. -/
theorem natDegree_f4Poly : f4Poly.natDegree = 2 := by rw [f4Poly_def]; compute_degree!

/-- `f4Poly` is monic. -/
theorem f4Poly_monic : f4Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_f4Poly, f4Poly_def]; compute_degree!

/-- `f4Poly` is irreducible over $\mathbb{F}_2$. -/
theorem f4Poly_irreducible : Irreducible f4Poly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [natDegree_f4Poly]
  · intro x hx
    rw [f4Poly_def, Polynomial.IsRoot.def] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> revert hx <;> decide

/-- Irreducibility fact for `f4Poly`, providing `Field (AdjoinRoot f4Poly)`. -/
instance instFactIrreducibleF4Poly : Fact (Irreducible f4Poly) := ⟨f4Poly_irreducible⟩

/-- The finite field $\mathbb{F}_4 = \mathbb{F}_2[x]/(x^2 + x + 1)$. -/
abbrev F4 : Type := AdjoinRoot f4Poly

/-- Characteristic $2$ instance on $\mathbb{F}_4$. -/
noncomputable instance instCharPF4 : CharP F4 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F4).injective 2

/-- Finite type instance on $\mathbb{F}_4$ via its $\mathbb{F}_2$-power basis. -/
noncomputable instance instFintypeF4 : Fintype F4 := quadAdjoinFintype f4Poly_monic

/-- $[\mathbb{F}_4 : \mathbb{F}_2] = 2$. -/
theorem finrank_F4 : Module.finrank (ZMod 2) F4 = 2 :=
  quadAdjoin_finrank f4Poly_monic natDegree_f4Poly

/-- $|\mathbb{F}_4| = 4$. -/
theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F4), finrank_F4]; norm_num

/-- The primitive root $\omega = \bar{x} \in \mathbb{F}_4$. -/
noncomputable def omega4 : F4 := AdjoinRoot.root f4Poly

/-- $\omega^2 = \omega + 1$ in $\mathbb{F}_4$. -/
theorem omega4_sq : omega4 ^ 2 = omega4 + 1 := by
  have hroot0 : aeval (AdjoinRoot.root f4Poly) f4Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot : aeval omega4 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by
    rw [← f4Poly_def]; exact hroot0
  simp only [map_add, map_pow, aeval_X, map_one] at hroot
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  linear_combination hroot - (omega4 + 1) * h2

/-- $\omega^3 = 1$ in $\mathbb{F}_4$. -/
theorem omega4_cube : omega4 ^ 3 = 1 := by
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  linear_combination (omega4 + 1) * omega4_sq + omega4 * h2

/-- $\omega^4 = \omega$ in $\mathbb{F}_4$. -/
theorem omega4_pow_four : omega4 ^ 4 = omega4 := by linear_combination omega4 * omega4_cube

private lemma linear_rep_omega4_eq_iff {a₁ b₁ a₂ b₂ : ZMod 2} :
    algebraMap (ZMod 2) F4 a₁ + algebraMap (ZMod 2) F4 b₁ * omega4 =
      algebraMap (ZMod 2) F4 a₂ + algebraMap (ZMod 2) F4 b₂ * omega4 ↔
      a₁ = a₂ ∧ b₁ = b₂ :=
  quadAdjoin_linear_rep_eq_iff f4Poly_monic natDegree_f4Poly

/-- $\omega$ is a primitive element of $\mathbb{F}_4$ (order $3$). -/
theorem isPrimitiveRoot_omega4 : IsPrimitiveRoot omega4 3 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨omega4_cube, fun l hl ↦ ?_⟩
  have hmod : omega4 ^ (l % 3) = 1 := by
    have hdiv : 3 * (l / 3) + l % 3 = l := Nat.div_add_mod l 3
    rw [← hdiv, pow_add, pow_mul, omega4_cube, one_pow, one_mul] at hl
    exact hl
  have hr0 : l % 3 = 0 := by
    by_contra hne
    have hlt : l % 3 < 3 := Nat.mod_lt l (by omega)
    have hpos : 0 < l % 3 := Nat.pos_of_ne_zero hne
    set r := l % 3
    interval_cases r
    · rw [pow_one] at hmod
      have h' : algebraMap (ZMod 2) F4 0 + algebraMap (ZMod 2) F4 1 * omega4 =
          algebraMap (ZMod 2) F4 1 + algebraMap (ZMod 2) F4 0 * omega4 := by
        simp only [map_zero, map_one, zero_add, one_mul, zero_mul, add_zero]; exact hmod
      exact absurd (linear_rep_omega4_eq_iff.mp h').1 (by decide)
    · rw [omega4_sq] at hmod
      have h' : algebraMap (ZMod 2) F4 1 + algebraMap (ZMod 2) F4 1 * omega4 =
          algebraMap (ZMod 2) F4 1 + algebraMap (ZMod 2) F4 0 * omega4 := by
        simp only [map_one, map_zero, one_mul, zero_mul, add_zero]; rw [add_comm]; exact hmod
      exact absurd (linear_rep_omega4_eq_iff.mp h').2 (by decide)
  exact Nat.dvd_of_mod_eq_zero hr0

/-- First quintic factor $1 + \omega^2 x + x^2 + x^3 + \omega x^4 + x^5 \in \mathbb{F}_4[x]$ of
Example 3.10 (`Template-AIMS_Mathematics.tex`, line 454). -/
noncomputable def example410Factor₁ : Polynomial F4 :=
  1 + C (omega4 ^ 2) * X + X ^ 2 + X ^ 3 + C omega4 * X ^ 4 + X ^ 5

/-- Second quintic factor $1 + \omega x + x^2 + x^3 + \omega^2 x^4 + x^5 \in \mathbb{F}_4[x]$ of
Example 3.10 (`Template-AIMS_Mathematics.tex`, line 454). -/
noncomputable def example410Factor₂ : Polynomial F4 :=
  1 + C omega4 * X + X ^ 2 + X ^ 3 + C (omega4 ^ 2) * X ^ 4 + X ^ 5

/-- The degree-$10$ generator polynomial $g(x) \in \mathbb{F}_4[x]$ of Examples 3.10 and 4.14.
Note that the printed coefficient vector `\pmb{g}` on line 464 of `Template-AIMS_Mathematics.tex`
erroneously ends with `1` in coordinate $21$, whereas the polynomial $g(x)$ on line 460 and
$\mathbf{w} = \Psi_\beta^{-1}(\pmb{g})$ on line 468 both have degree-$10$ trailing coefficient
$g_{21} = 0$. -/
noncomputable def example410GenPoly : Polynomial F4 :=
  1 + C omega4 * X ^ 2 + X ^ 4 + X ^ 6 + C (omega4 ^ 2) * X ^ 8 + X ^ 10

/-- Example 3.10 (Part 2): $g(x) = (1 + \omega^2 x + x^2 + x^3 + \omega x^4 + x^5)^2 =
1 + \omega x^2 + x^4 + x^6 + \omega^2 x^8 + x^{10}$ (`Template-AIMS_Mathematics.tex`,
line 460). -/
theorem example410GenPoly_eq_sq : example410Factor₁ ^ 2 = example410GenPoly := by
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  have hc2_zero : (2 : Polynomial F4) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  rw [example410Factor₁, example410GenPoly]
  have hc4 : (C (omega4 ^ 2) : Polynomial F4) ^ 2 = C omega4 := by
    rw [← map_pow, show (omega4 ^ 2) ^ 2 = omega4 ^ 4 by ring, omega4_pow_four]
  have hc2 : (C omega4 : Polynomial F4) ^ 2 = C (omega4 ^ 2) := by rw [← map_pow]
  linear_combination
    (C (omega4 ^ 2) * X + X ^ 2 + X ^ 3 + C omega4 * X ^ 4 + X ^ 5 +
      C (omega4 ^ 2) * X ^ 3 + C (omega4 ^ 2) * X ^ 4 +
      C (omega4 ^ 2) * C omega4 * X ^ 5 + C (omega4 ^ 2) * X ^ 6 + X ^ 5 +
      C omega4 * X ^ 6 + X ^ 7 + C omega4 * X ^ 7 + X ^ 8 + C omega4 * X ^ 9) * hc2_zero +
    X ^ 2 * hc4 + X ^ 8 * hc2

private lemma example410Factor₂_sq :
    example410Factor₂ ^ 2 =
      1 + C (omega4 ^ 2) * X ^ 2 + X ^ 4 + X ^ 6 + C omega4 * X ^ 8 + X ^ 10 := by
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  have hc2_zero : (2 : Polynomial F4) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  rw [example410Factor₂]
  have hc4 : (C (omega4 ^ 2) : Polynomial F4) ^ 2 = C omega4 := by
    rw [← map_pow, show (omega4 ^ 2) ^ 2 = omega4 ^ 4 by ring, omega4_pow_four]
  have hc2 : (C omega4 : Polynomial F4) ^ 2 = C (omega4 ^ 2) := by rw [← map_pow]
  linear_combination
    (C omega4 * X + X ^ 2 + X ^ 3 + C (omega4 ^ 2) * X ^ 4 + X ^ 5 +
      C omega4 * X ^ 3 + C omega4 * X ^ 4 +
      C omega4 * C (omega4 ^ 2) * X ^ 5 + C omega4 * X ^ 6 + X ^ 5 +
      C (omega4 ^ 2) * X ^ 6 + X ^ 7 + C (omega4 ^ 2) * X ^ 7 + X ^ 8 +
      C (omega4 ^ 2) * X ^ 9) * hc2_zero +
    X ^ 2 * hc2 + X ^ 8 * hc4

/-- Example 3.10 (Part 1): Squared three-factor decomposition of $x^{22} - 1$ over
$\mathbb{F}_4$ (`Template-AIMS_Mathematics.tex`, lines 452–455). -/
theorem example410_factorization :
    (1 + X) ^ 2 * example410Factor₁ ^ 2 * example410Factor₂ ^ 2 =
      (X ^ 22 - 1 : Polynomial F4) := by
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  have hc2_zero : (2 : Polynomial F4) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  have hsq1 : (1 + X : Polynomial F4) ^ 2 = 1 + X ^ 2 := by linear_combination X * hc2_zero
  rw [hsq1, example410GenPoly_eq_sq, example410Factor₂_sq, example410GenPoly]
  have hw_sum : (C omega4 : Polynomial F4) + C (omega4 ^ 2) = 1 := by
    rw [← map_add, omega4_sq]
    have heq : omega4 + (omega4 + 1) = 1 := by linear_combination omega4 * h2
    rw [heq, map_one]
  have hw_prod : (C omega4 : Polynomial F4) * C (omega4 ^ 2) = 1 := by
    rw [← map_mul, show omega4 * omega4 ^ 2 = omega4 ^ 3 by ring, omega4_cube, map_one]
  have hw_sq_sum : (C omega4 : Polynomial F4) ^ 2 + (C (omega4 ^ 2)) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, show (omega4 ^ 2) ^ 2 = omega4 ^ 4 by ring, omega4_pow_four,
      add_comm]
    exact hw_sum
  have hsub : (X ^ 22 - 1 : Polynomial F4) = X ^ 22 + 1 := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  rw [hsub]
  have hmid : (1 + C omega4 * X ^ 2 + X ^ 4 + X ^ 6 + C (omega4 ^ 2) * X ^ 8 + X ^ 10) *
      (1 + C (omega4 ^ 2) * X ^ 2 + X ^ 4 + X ^ 6 + C omega4 * X ^ 8 + X ^ 10) =
      1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 16 + X ^ 18 + X ^ 20 := by
    linear_combination
      (X ^ 2 + X ^ 6 + 2 * X ^ 8 + 2 * X ^ 12 + X ^ 14 + X ^ 18) * hw_sum +
      (X ^ 4 + X ^ 16) * hw_prod + X ^ 10 * hw_sq_sum +
      (X ^ 4 + X ^ 6 + X ^ 8 + 2 * X ^ 10 + X ^ 12 + X ^ 14 + X ^ 16) * hc2_zero
  rw [mul_assoc, hmid]
  linear_combination
    (X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 16 + X ^ 18 + X ^ 20) * hc2_zero

/-- The irreducible polynomial $x^2 + x + \omega \in \mathbb{F}_4[x]$ defining
$\mathbb{F}_{16} / \mathbb{F}_4$. -/
noncomputable def f16Poly : Polynomial F4 := X ^ 2 + X + C omega4

/-- Defining equation for `f16Poly`. -/
theorem f16Poly_def : f16Poly = X ^ 2 + X + C omega4 := by unfold f16Poly; rfl

/-- `f16Poly` has degree $2$. -/
theorem natDegree_f16Poly : f16Poly.natDegree = 2 := by rw [f16Poly_def]; compute_degree!

/-- `f16Poly` is monic. -/
theorem f16Poly_monic : f16Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_f16Poly, f16Poly_def]; compute_degree!

/-- `f16Poly` is irreducible over $\mathbb{F}_4$. -/
theorem f16Poly_irreducible : Irreducible f16Poly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [natDegree_f16Poly]
  · intro x hx
    rw [f16Poly_def, Polynomial.IsRoot.def] at hx
    simp only [eval_add, eval_pow, eval_X, eval_C] at hx
    obtain ⟨a, b, hx_eq⟩ := quadAdjoin_exists_linear_rep f4Poly_monic natDegree_f4Poly x
    have hω_ne : omega4 ≠ 0 := fun h0 ↦ absurd (linear_rep_omega4_eq_iff.mp
      (by simpa using h0 : algebraMap (ZMod 2) F4 0 + algebraMap (ZMod 2) F4 1 * omega4 =
        algebraMap (ZMod 2) F4 0 + algebraMap (ZMod 2) F4 0 * omega4)).2 (by decide)
    have hω1_ne : omega4 + 1 ≠ 0 := fun h0 ↦ absurd (linear_rep_omega4_eq_iff.mp
      (by simp only [map_one, map_zero, one_mul, zero_mul, add_zero]; rw [add_comm]; exact h0 :
        algebraMap (ZMod 2) F4 1 + algebraMap (ZMod 2) F4 1 * omega4 =
        algebraMap (ZMod 2) F4 0 + algebraMap (ZMod 2) F4 0 * omega4)).1 (by decide)
    have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
    have h02 : ((fun i : ZMod 2 ↦ i) ⟨0, by decide⟩) = 0 := rfl
    have h12 : ((fun i : ZMod 2 ↦ i) ⟨1, by decide⟩) = 1 := rfl
    fin_cases a <;> fin_cases b <;>
      simp only [hx_eq, h02, h12, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hx
    · exact hω_ne (by simpa using hx)
    · exact hω1_ne (by
        change omega4 ^ 2 + omega4 + omega4 = 0 at hx
        linear_combination hx - omega4_sq - omega4 * h2)
    · exact hω_ne (by linear_combination hx - h2)
    · exact hω1_ne (by
        change (1 + omega4) ^ 2 + (1 + omega4) + omega4 = 0 at hx
        linear_combination hx - omega4_sq - (2 * omega4 + 1) * h2)

/-- Irreducibility fact for `f16Poly`, providing `Field (AdjoinRoot f16Poly)`. -/
instance instFactIrreducibleF16Poly : Fact (Irreducible f16Poly) := ⟨f16Poly_irreducible⟩

/-- The finite field $\mathbb{F}_{16} = \mathbb{F}_4[x]/(x^2 + x + \omega)$. -/
abbrev F16 : Type := AdjoinRoot f16Poly

/-- Characteristic $2$ instance on $\mathbb{F}_{16}$. -/
noncomputable instance instCharPF16 : CharP F16 2 :=
  charP_of_injective_algebraMap (algebraMap F4 F16).injective 2

/-- Finite type instance on $\mathbb{F}_{16}$ via its $\mathbb{F}_4$-power basis. -/
noncomputable instance instFintypeF16 : Fintype F16 := quadAdjoinFintype f16Poly_monic

/-- $[\mathbb{F}_{16} : \mathbb{F}_4] = 2$. -/
theorem finrank_F16 : Module.finrank F4 F16 = 2 :=
  quadAdjoin_finrank f16Poly_monic natDegree_f16Poly

/-- $|\mathbb{F}_{16}| = 16$. -/
theorem card_F16 : Fintype.card F16 = 16 := by
  rw [Module.card_eq_pow_finrank (K := F4) (V := F16), finrank_F16, card_F4]; norm_num

/-- The primitive root $\beta = \bar{x} \in \mathbb{F}_{16}$. -/
noncomputable def beta16 : F16 := AdjoinRoot.root f16Poly

/-- $\beta^2 = \beta + \omega$ in $\mathbb{F}_{16}$. -/
theorem beta16_sq : beta16 ^ 2 = beta16 + algebraMap F4 F16 omega4 := by
  have hroot0 : aeval (AdjoinRoot.root f16Poly) f16Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot : aeval beta16 (X ^ 2 + X + C omega4 : F4[X]) = 0 := by
    rw [← f16Poly_def]; exact hroot0
  simp only [map_add, map_pow, aeval_X, aeval_C] at hroot
  have h2 : (2 : F16) = 0 := CharP.cast_eq_zero F16 2
  linear_combination hroot - (beta16 + algebraMap F4 F16 omega4) * h2

/-- $\beta^5 = \omega$ in $\mathbb{F}_{16}$. -/
theorem beta16_pow_five : beta16 ^ 5 = algebraMap F4 F16 omega4 := by
  have h2 : (2 : F16) = 0 := CharP.cast_eq_zero F16 2
  have hw2 : algebraMap F4 F16 (omega4 ^ 2) = algebraMap F4 F16 omega4 + 1 := by
    rw [omega4_sq, map_add, map_one]
  have hb4 : beta16 ^ 4 = beta16 + 1 := by
    linear_combination
      (beta16 ^ 2 + beta16 + algebraMap F4 F16 omega4 + 1) * beta16_sq -
      map_pow (algebraMap F4 F16) omega4 2 + hw2 +
      (beta16 * algebraMap F4 F16 omega4 + algebraMap F4 F16 omega4) * h2
  linear_combination beta16 * hb4 + beta16_sq + beta16 * h2

/-- $\beta$ is a primitive element of $\mathbb{F}_{16}$ (order $15$). -/
theorem isPrimitiveRoot_beta16 : IsPrimitiveRoot beta16 15 := by
  have hpow15 : beta16 ^ 15 = 1 := by
    calc beta16 ^ 15 = (beta16 ^ 5) ^ 3 := by ring
      _ = algebraMap F4 F16 (omega4 ^ 3) := by rw [beta16_pow_five, map_pow]
      _ = 1 := by rw [omega4_cube, map_one]
  rw [IsPrimitiveRoot.iff_def]; refine ⟨hpow15, fun l hl ↦ ?_⟩
  have h3_ne : beta16 ^ 3 ≠ 1 := fun h3 ↦ by
    have hb2 : beta16 ^ 2 = algebraMap F4 F16 omega4 := by
      linear_combination -beta16 ^ 2 * h3 + beta16_pow_five
    have hb0 : beta16 = 0 := by linear_combination hb2 - beta16_sq
    rw [hb0, zero_pow (by decide)] at h3; exact zero_ne_one h3
  have h5_ne : beta16 ^ 5 ≠ 1 := by
    rw [beta16_pow_five, ← map_one (algebraMap F4 F16)]; intro h5
    exact isPrimitiveRoot_omega4.ne_one (by decide) ((algebraMap F4 F16).injective h5)
  have hord_eq : orderOf beta16 = 15 := by
    have hd_mem : orderOf beta16 ∈ Nat.divisors 15 :=
      Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hpow15, by decide⟩
    have hdiv15 : ∀ d ∈ Nat.divisors 15, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by decide
    rcases hdiv15 _ hd_mem with hd1 | hd3 | hd5 | hd15
    · have h1 : beta16 ^ 1 = 1 := hd1 ▸ pow_orderOf_eq_one beta16
      exact absurd (by rw [show beta16 ^ 3 = (beta16 ^ 1) ^ 3 by ring, h1, one_pow]) h3_ne
    · exact absurd (hd3 ▸ pow_orderOf_eq_one beta16) h3_ne
    · exact absurd (hd5 ▸ pow_orderOf_eq_one beta16) h5_ne
    · exact hd15
  rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hl

/-- $\beta$ is a primitive $(|\mathbb{F}_{16}| - 1)$-th root of unity. -/
theorem isPrimitiveRoot_beta16_card : IsPrimitiveRoot beta16 (Fintype.card F16 - 1) := by
  rw [card_F16]; exact isPrimitiveRoot_beta16

/-- The quaternary cyclic code $\mathscr{D} = \langle g(x) \rangle$ of length $22$ in
Examples 3.10 and 4.14. -/
noncomputable def example410CyclicCode : LinearCode F4 (Fin 22) :=
  cyclicCodeOfGenPoly 22 example410GenPoly

/-- The $16$-ary additive conjucyclic code $\mathscr{C} = \Psi_\beta^{-1}(\mathscr{D})$ of
length $11$ in Examples 3.10 and 4.14 (`Template-AIMS_Mathematics.tex`, line 458). -/
noncomputable def example410Code : Submodule F4 (Fin 11 → F16) :=
  example410CyclicCode.map
    (traceFlatEquiv finrank_F16 isPrimitiveRoot_beta16_card 11).symm.toLinearMap

private lemma example410GenPoly_dvd : example410GenPoly ∣ (X ^ 22 - 1 : Polynomial F4) := by
  refine ⟨(1 + X) ^ 2 * example410Factor₂ ^ 2, ?_⟩
  rw [← example410GenPoly_eq_sq, ← example410_factorization]; ring

private lemma natDegree_example410GenPoly : example410GenPoly.natDegree = 10 := by
  rw [example410GenPoly]; compute_degree!

/-- Example 3.10 (Part 3): $\mathscr{C}$ is a $16$-ary additive conjucyclic code of length $11$
with $\dim_{\mathbb{F}_4}(\mathscr{C}) = 12$ and $|\mathscr{C}| = 4^{12}$
(`Template-AIMS_Mathematics.tex`, lines 458–480). -/
theorem example410Code_properties :
    IsConjucyclicCode example410Code ∧
      Module.finrank F4 example410Code = 12 ∧
      @Fintype.card example410Code (submoduleFintype _) = 4 ^ 12 := by
  have hD_cyc : IsCyclicCode example410CyclicCode :=
    isCyclicCode_cyclicCodeOfGenPoly example410GenPoly_dvd
  have hC_cyc : IsConjucyclicCode example410Code := by
    rw [isConjucyclicCode_iff_isCyclicCode finrank_F16 isPrimitiveRoot_beta16_card]
    have hmap : example410Code.map
        (traceFlatEquiv finrank_F16 isPrimitiveRoot_beta16_card 11).toLinearMap =
        example410CyclicCode := by ext w; simp [example410Code]
    rwa [hmap]
  have hdim : Module.finrank F4 example410Code = 12 := by
    rw [example410Code,
      (traceFlatEquiv finrank_F16 isPrimitiveRoot_beta16_card 11).symm.finrank_map_eq,
      example410CyclicCode, finrank_cyclicCodeOfGenPoly example410GenPoly_dvd,
      natDegree_example410GenPoly]
  refine ⟨hC_cyc, hdim, ?_⟩
  rw [@Module.card_eq_pow_finrank F4 example410Code _ _ _ _ (submoduleFintype _), hdim, card_F4]

private lemma alternatingInner_eq_neg_symplecticForm_traceInterleave {Fq Fq2 : Type*} [Field Fq]
    [Fintype Fq] [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (u v : Fin n → Fq2) :
    alternatingInner hq2 β u v =
      -TauCeti.symplecticForm (traceInterleaveEquiv hq2 hβ n u)
        (traceInterleaveEquiv hq2 hβ n v) := by
  apply (algebraMap Fq Fq2).injective
  rw [map_neg, algebraMap_alternatingInner, TauCeti.symplecticForm_apply, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1; ext i
  simp only [traceInterleaveEquiv_apply_fst, traceInterleaveEquiv_apply_snd, map_sub, map_mul,
    algebraMap_trace hq2, conj_conj hq2]
  ring

private noncomputable def swapHalf11 : (Fin 22 → F4) →ₗ[F4] (Fin 22 → F4) :=
  ((splitHalfEquiv F4 11).toLinearMap.comp
    ((LinearMap.snd F4 (Fin 11 → F4) (Fin 11 → F4)).prod
      (LinearMap.fst F4 (Fin 11 → F4) (Fin 11 → F4)))).comp
    (splitHalfEquiv F4 11).symm.toLinearMap

private lemma swapHalf11_splitHalf (p : (Fin 11 → F4) × (Fin 11 → F4)) :
    swapHalf11 (splitHalfEquiv F4 11 p) = splitHalfEquiv F4 11 (p.2, p.1) := by
  simp only [swapHalf11, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.snd_apply, LinearMap.fst_apply]

private lemma dotProduct_swapHalf11 (p q : (Fin 11 → F4) × (Fin 11 → F4)) :
    splitHalfEquiv F4 11 p ⬝ᵥ swapHalf11 (splitHalfEquiv F4 11 q) =
      TauCeti.symplecticForm p q := by
  rw [swapHalf11_splitHalf, dotProduct, Fin.sum_univ_add (a := 11) (b := 11)]
  have h1 : (∑ i : Fin 11,
      splitHalfEquiv F4 11 p (Fin.castAdd 11 i) *
        splitHalfEquiv F4 11 (q.2, q.1) (Fin.castAdd 11 i)) = p.1 ⬝ᵥ q.2 := by
    rw [dotProduct]; congr 1; ext i
    exact congrArg₂ (· * ·) (splitHalfEquiv_apply_left p i) (splitHalfEquiv_apply_left (q.2, q.1) i)
  have h2 : (∑ i : Fin 11,
      splitHalfEquiv F4 11 p (Fin.natAdd 11 i) *
        splitHalfEquiv F4 11 (q.2, q.1) (Fin.natAdd 11 i)) = p.2 ⬝ᵥ q.1 := by
    rw [dotProduct]; congr 1; ext i
    have hi : (Fin.natAdd 11 i : Fin 22) = ⟨11 + i, by omega⟩ := by ext; simp [Nat.add_comm]
    rw [hi, splitHalfEquiv_apply_right, splitHalfEquiv_apply_right]
  rw [h1, h2, TauCeti.symplecticForm_apply, sub_eq_add_neg, CharTwo.neg_eq]

private lemma reverse_example410Factor₂ :
    example410Factor₂.reverse = example410Factor₁ := by
  have hdeg : example410Factor₂.natDegree = 5 := by rw [example410Factor₂]; compute_degree!
  ext k; rw [Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ 5
  · rw [Polynomial.revAt_le hk, example410Factor₂, example410Factor₁]
    interval_cases k <;>
      simp only [Nat.reduceSub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> norm_num
  · have hdeg1 : example410Factor₁.natDegree = 5 := by rw [example410Factor₁]; compute_degree!
    have hrev : Polynomial.revAt 5 k = k := ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
    rw [hrev, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma reverse_cofactor_example410 :
    ((1 + X) ^ 2 * example410Factor₂ ^ 2).reverse = (1 + X) ^ 2 * example410GenPoly := by
  have h1rev : (1 + X : Polynomial F4).reverse = 1 + X := by
    have hdeg1 : (1 + X : Polynomial F4).natDegree = 1 := by compute_degree!
    ext k; rw [Polynomial.coeff_reverse, hdeg1]
    by_cases hk : k ≤ 1
    · rw [Polynomial.revAt_le hk]
      interval_cases k <;>
        simp only [Nat.reduceSub, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_X] <;> norm_num
    · have hrev : Polynomial.revAt 1 k = k := ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
      rw [hrev]
  rw [Polynomial.reverse_mul_of_domain, sq (1 + X), sq example410Factor₂,
    Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain, h1rev,
    reverse_example410Factor₂, ← sq, ← sq, example410GenPoly_eq_sq]

private lemma codewordToPoly_swapHalf11 (w : Fin 22 → F4) :
    codewordToPoly (swapHalf11 w) +
      (X ^ 22 - 1) * (∑ i : Fin 11, C (w ⟨11 + i, by omega⟩) * X ^ (i : ℕ)) =
      X ^ 11 * codewordToPoly w := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (splitHalfEquiv F4 11).surjective w
  have h2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  have hc2_zero : (2 : Polynomial F4) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  have hpoly (x y : Fin 11 → F4) :
      codewordToPoly (splitHalfEquiv F4 11 (x, y)) =
        (∑ i : Fin 11, C (x i) * X ^ (i : ℕ)) +
        (∑ i : Fin 11, C (y i) * X ^ (11 + (i : ℕ))) := by
    change (∑ i : Fin 22, Polynomial.monomial (i : ℕ) (splitHalfEquiv F4 11 (x, y) i)) = _
    rw [Fin.sum_univ_add (a := 11) (b := 11)]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have hcast : (Fin.castAdd 11 i : Fin 22) = ⟨i, by omega⟩ := rfl
      rw [hcast, splitHalfEquiv_apply_left, ← Polynomial.C_mul_X_pow_eq_monomial]
    · have hi : (Fin.natAdd 11 i : Fin 22) = ⟨11 + i, by omega⟩ := by ext; simp [Nat.add_comm]
      rw [hi, splitHalfEquiv_apply_right, ← Polynomial.C_mul_X_pow_eq_monomial]
  have htail : (∑ i : Fin 11, C (splitHalfEquiv F4 11 (a, b) ⟨11 + i, by omega⟩) * X ^ (i : ℕ)) =
      ∑ i : Fin 11, C (b i) * X ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [splitHalfEquiv_apply_right]
  rw [swapHalf11_splitHalf, hpoly b a, hpoly a b, htail,
    show (X ^ 22 - 1 : Polynomial F4) = X ^ 22 + 1 by rw [sub_eq_add_neg, CharTwo.neg_eq],
    mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hsum1 : (∑ x : Fin 11, X ^ 11 * (C (a x) * X ^ (x : ℕ))) =
      ∑ i : Fin 11, C (a i) * X ^ (11 + (i : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  have hsum2 : (∑ x : Fin 11, X ^ 11 * (C (b x) * X ^ (11 + (x : ℕ)))) =
      ∑ x : Fin 11, X ^ 22 * (C (b x) * X ^ (x : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_left_comm (X ^ 11), ← pow_add,
        show 11 + (11 + (i : ℕ)) = 22 + (i : ℕ) by omega, pow_add]; ring
  have h1S : (∑ i : Fin 11, 1 * (C (b i) * X ^ (i : ℕ))) =
      ∑ i : Fin 11, C (b i) * X ^ (i : ℕ) :=
    Finset.sum_congr rfl fun _ _ ↦ one_mul _
  rw [hsum1, hsum2, h1S]
  linear_combination (∑ i : Fin 11, C (b i) * X ^ (i : ℕ)) * hc2_zero

private lemma traceFlatEquiv_eq_splitHalf_traceInterleave {Fq Fq2 : Type*} [Field Fq]
    [Fintype Fq] [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (v : Fin n → Fq2) :
    traceFlatEquiv hq2 hβ n v = splitHalfEquiv Fq n (traceInterleaveEquiv hq2 hβ n v) := by
  ext ⟨k, hk⟩
  by_cases hkn : k < n
  · have hkidx : (⟨k, hk⟩ : Fin (2 * n)) = ⟨(⟨k, hkn⟩ : Fin n), by omega⟩ := rfl
    rw [hkidx, traceFlatEquiv_apply_left, splitHalfEquiv_apply_left, traceInterleaveEquiv_apply_fst]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = n + j := ⟨k - n, by omega⟩
    have hjn : j < n := by omega
    have hkidx : (⟨n + j, hk⟩ : Fin (2 * n)) = ⟨n + (⟨j, hjn⟩ : Fin n), by omega⟩ := rfl
    rw [hkidx, traceFlatEquiv_apply_right, splitHalfEquiv_apply_right,
      traceInterleaveEquiv_apply_snd]

/-- Example 4.14 (Part 1): $\mathscr{C}$ is alternating dual-containing
($\mathscr{C}^{\perp_{a,\beta}} \subseteq \mathscr{C}$) (`Template-AIMS_Mathematics.tex`,
lines 754). -/
theorem alternatingDual_example410Code_le :
    alternatingDual finrank_F16 beta16 example410Code ≤ example410Code := by
  let ψ := traceFlatEquiv finrank_F16 isPrimitiveRoot_beta16_card 11
  intro v hv; rw [mem_alternatingDual] at hv
  have hdual : swapHalf11 (ψ v) ∈ Submodule.euclideanDual example410CyclicCode := by
    rw [Submodule.mem_euclideanDual]; intro d hd
    have h0 := hv (ψ.symm d) (Submodule.mem_map_of_mem hd)
    rw [alternatingInner_eq_neg_symplecticForm_traceInterleave finrank_F16
      isPrimitiveRoot_beta16_card, neg_eq_zero] at h0
    have hd_eq : d = splitHalfEquiv F4 11
        (traceInterleaveEquiv finrank_F16 isPrimitiveRoot_beta16_card 11 (ψ.symm d)) := by
      rw [← traceFlatEquiv_eq_splitHalf_traceInterleave]; exact (ψ.apply_symm_apply d).symm
    have hv_eq : ψ v = splitHalfEquiv F4 11
        (traceInterleaveEquiv finrank_F16 isPrimitiveRoot_beta16_card 11 v) :=
      traceFlatEquiv_eq_splitHalf_traceInterleave finrank_F16 isPrimitiveRoot_beta16_card 11 v
    rw [hd_eq, hv_eq, dotProduct_swapHalf11]; exact h0
  have hmul_eq : ((1 + X) ^ 2 * example410Factor₂ ^ 2) * example410GenPoly =
      (X ^ 22 - 1 : Polynomial F4) := by
    rw [← example410GenPoly_eq_sq, ← example410_factorization]; ring
  rw [example410CyclicCode,
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul_eq,
    reverse_cofactor_example410, mem_cyclicCodeOfGenPoly] at hdual
  have hdvd_swap : example410GenPoly ∣ codewordToPoly (swapHalf11 (ψ v)) :=
    dvd_trans (dvd_mul_left example410GenPoly ((1 + X) ^ 2)) hdual
  have hdvd_X11 : example410GenPoly ∣ X ^ 11 * codewordToPoly (ψ v) := by
    rw [← codewordToPoly_swapHalf11 (ψ v)]
    exact dvd_add hdvd_swap (dvd_mul_of_dvd_left example410GenPoly_dvd _)
  have hcop : IsCoprime (X ^ 11) example410GenPoly := by
    refine IsCoprime.pow_left ?_
    have h1 : example410GenPoly = 1 + X *
        (C omega4 * X + X ^ 3 + X ^ 5 + C (omega4 ^ 2) * X ^ 7 + X ^ 9) := by
      rw [example410GenPoly]; ring
    rw [h1]
    exact ⟨-(C omega4 * X + X ^ 3 + X ^ 5 + C (omega4 ^ 2) * X ^ 7 + X ^ 9), 1, by ring⟩
  have hpsiv_mem : ψ v ∈ example410CyclicCode :=
    mem_cyclicCodeOfGenPoly.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd_X11)
  rw [example410Code, Submodule.mem_map]
  exact ⟨ψ v, hpsiv_mem, ψ.symm_apply_apply v⟩

/-- The symplectic stabilizer submodule $S = \Phi(\mathscr{C})^{\perp_s} \le \mathbb{F}_4^{11}
\times \mathbb{F}_4^{11}$ associated to Example 4.14. -/
noncomputable def example410Stabilizer : Submodule F4 ((Fin 11 → F4) × (Fin 11 → F4)) :=
  TauCeti.symplecticDual
    (example410Code.map
      (traceInterleaveEquiv finrank_F16 isPrimitiveRoot_beta16_card 11).toLinearMap)

/-- Example 4.14 (Part 2): The alternating dual-containing code $\mathscr{C}$ yields a pure
$[[11, 1, \ge d]]_4$ quantum stabilizer code ($S \le S^{\perp_s}$, $0$ ebits, $1$ logical qudit,
minimum distance bounded below by $w_h(\mathscr{C})$) (`Template-AIMS_Mathematics.tex`,
lines 754–755). -/
theorem example410Stabilizer_parameters :
    example410Stabilizer ≤ TauCeti.symplecticDual example410Stabilizer ∧
      (Module.finrank F4 example410Stabilizer -
        Module.finrank F4 (TauCeti.symplecticHull example410Stabilizer)) / 2 = 0 ∧
      (Module.finrank F4 (TauCeti.symplecticDual example410Stabilizer) -
        Module.finrank F4 (TauCeti.symplecticHull example410Stabilizer)) / 2 = 1 ∧
      (∀ v ∈ TauCeti.symplecticDual example410Stabilizer, v ≠ 0 →
        Set.hammingMinDist (example410Code : Set (Fin 11 → F16)) ≤
          TauCeti.symplecticWeight v) := by
  let Φ := traceInterleaveEquiv finrank_F16 isPrimitiveRoot_beta16_card 11
  let M : Submodule F4 ((Fin 11 → F4) × (Fin 11 → F4)) := example410Code.map Φ.toLinearMap
  have hS_le_M : example410Stabilizer ≤ M := by
    intro w hw; rw [example410Stabilizer, TauCeti.mem_symplecticDual] at hw
    have hv_dual : Φ.symm w ∈ alternatingDual finrank_F16 beta16 example410Code := by
      rw [mem_alternatingDual]; intro u hu
      rw [alternatingInner_eq_neg_symplecticForm_traceInterleave finrank_F16
        isPrimitiveRoot_beta16_card, neg_eq_zero]
      have hΦsymm : Φ (Φ.symm w) = w := Φ.apply_symm_apply w
      change TauCeti.symplecticForm (Φ u) (Φ (Φ.symm w)) = 0
      rw [hΦsymm]; exact hw (Φ u) (Submodule.mem_map_of_mem hu)
    rw [Submodule.mem_map]
    exact ⟨Φ.symm w, alternatingDual_example410Code_le hv_dual, Φ.apply_symm_apply w⟩
  have hS_iso : example410Stabilizer ≤ TauCeti.symplecticDual example410Stabilizer := by
    rw [example410Stabilizer, TauCeti.symplecticDual_symplecticDual]; exact hS_le_M
  have hhull : TauCeti.symplecticHull example410Stabilizer = example410Stabilizer := by
    rw [TauCeti.symplecticHull_def]; exact inf_of_le_left hS_iso
  have hdimM : Module.finrank F4 M = 12 := by
    rw [Φ.finrank_map_eq, example410Code_properties.2.1]
  have hdimS : Module.finrank F4 example410Stabilizer = 10 := by
    have horth := LinearMap.BilinForm.finrank_orthogonal TauCeti.nondegenerate_symplecticForm M
    have hamb : Module.finrank F4 ((Fin 11 → F4) × (Fin 11 → F4)) = 22 := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have horth_eq : example410Stabilizer =
        (TauCeti.symplecticForm :
          LinearMap.BilinForm F4 ((Fin 11 → F4) × (Fin 11 → F4))).orthogonal M := by
      ext v; simp [example410Stabilizer, M, Φ, TauCeti.mem_symplecticDual]
    rw [horth_eq, horth, hamb, hdimM]
  refine ⟨hS_iso, ?_, ?_, ?_⟩
  · rw [hhull, Nat.sub_self, Nat.zero_div]
  · rw [hhull, hdimS, example410Stabilizer, TauCeti.symplecticDual_symplecticDual, hdimM]
  · intro v hv hv0; rw [example410Stabilizer, TauCeti.symplecticDual_symplecticDual] at hv
    rw [hammingMinDist_eq_symplecticMinWeight finrank_F16 isPrimitiveRoot_beta16_card
      example410Code, TauCeti.symplecticWeight_def]
    let φ : ((Fin 11 → F4) × (Fin 11 → F4)) → (Fin 11 → F4 × F4) :=
      fun u i ↦ (u.1 i, u.2 i)
    have h0 : (0 : Fin 11 → F4 × F4) ∈ φ '' (M : Set ((Fin 11 → F4) × (Fin 11 → F4))) :=
      ⟨0, M.zero_mem, rfl⟩
    have hmem : φ v ∈ φ '' (M : Set ((Fin 11 → F4) × (Fin 11 → F4))) := ⟨v, hv, rfl⟩
    have hne : φ v ≠ 0 := by
      intro h; apply hv0; ext i
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
    exact Set.hammingMinDist_le_hammingNorm h0 hmem hne

end Example410

end Papers.arxiv_2007_03963
