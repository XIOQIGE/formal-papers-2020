module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Felipe Prieto-Martínez, "A solution to
   two old problems by Menger concerning angle spaces", arXiv:2011.12152 (v3),
   https://arxiv.org/abs/2011.12152v3. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AngleSpace
public import Papers.arxiv_2011_12152.Basic
public import Papers.arxiv_2011_12152.Trigon
public import Papers.arxiv_2011_12152.TetragonDegenerate
public import Papers.arxiv_2011_12152.TetragonMetrizability
public import Papers.arxiv_2011_12152.PropagatedDist
public import Papers.arxiv_2011_12152.PentagonHexagon
public import Papers.arxiv_2011_12152.Fin5Metrizability
public import Papers.arxiv_2011_12152.GlobalCompatibility
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Section 3 (Part IIIe): General Euclidean-Compatibility Characterization

Formalizes the intrinsic global compatibility bridge
(`exists_euclideanCompatible_metric_iff_of_isNonTrivial`) and trivial-space analysis
(`manuscript.tex:276, 380-595`) of Prieto-Martínez (`arXiv:2011.12152v3`) under standard Lean
axioms:

1. **Necessity lemmas**: any angle space `S` admitting a Euclidean-compatible metric `m`
   satisfies `S.IsEuclidean`, `SatisfiesSecondAxiomOfCollinearity S`,
   `SatisfiesTetragonMetrizability S`, and `SatisfiesGlobalCompatibility S`.
2. **Intrinsic characterization for non-trivial angle spaces
   (`exists_euclideanCompatible_metric_iff_of_isNonTrivial`)**: a non-trivial angle space `S`
   admits a Euclidean-compatible metric if and only if those four compatibility conditions hold,
   and in that case the metric is unique up to multiplication by a positive constant (see
   `FourPointCharacterization` for the `v3` four-point-subspace formulation of ).
3. **Trivial-space analysis (`manuscript.tex:276, 380`)**:
   - `trivial_fin4_satisfies_AD_nonunique`: a 4-point trivial angle space satisfies compatibility
     while admitting non-proportional compatible metrics (illustrating why non-triviality is
     essential for uniqueness in ).
   - `lexRealAngleSpace` and `not_exists_euclideanCompatible_metric_lexReal`: the trivial angle
     space on the lexicographic plane `ℝ ×ₗ ℝ` has uncountably many points, yet admits no
     Euclidean-compatible metric (refuting `manuscript.tex:276`'s claim that trivial angle spaces
     always admit infinitely many Euclidean-compatible distance functions).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Necessity of Conditions (A)–(D) -/

section Necessity

/-- **Necessity of `(A)` (`S.IsEuclidean`)**: every angle space admitting a Euclidean-compatible
metric is Euclidean. -/
theorem isEuclidean_of_isEuclideanCompatible {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    S.IsEuclidean := by
  rw [AngleSpace.isEuclidean_iff]
  intro a b c hab hbc hac
  have hsum := angle_sum_eq_pi_of_isEuclideanCompatible_trigon hm hab hbc hac
  have hf := S.isAngleFunction
  rw [← hf.comm hac.symm hab.symm, ← hf.comm hbc hac] at hsum
  linarith

private lemma fin4_inj' {X : Type*} {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij hab | exact absurd hij hab.symm
    | exact absurd hij hac | exact absurd hij hac.symm
    | exact absurd hij had | exact absurd hij had.symm
    | exact absurd hij hbc | exact absurd hij hbc.symm
    | exact absurd hij hbd | exact absurd hij hbd.symm
    | exact absurd hij hcd | exact absurd hij hcd.symm

/-- **Necessity of `(B)` (`SatisfiesSecondAxiomOfCollinearity`)**: every angle space admitting a
Euclidean-compatible metric satisfies the Second Axiom of Collinearity. -/
theorem satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    SatisfiesSecondAxiomOfCollinearity S := by
  rw [satisfiesSecondAxiomOfCollinearity_iff]
  intro a b c d hab hbc hac hda hdb hdc habc hnd_ab hnd_ac hnd_bc
  let z : Fin 4 → X := ![a, b, c, d]
  have hz : Function.Injective z := fin4_inj' hab hac hda.symm hbc hdb.symm hdc.symm
  have heuc := isEuclidean_of_isEuclideanCompatible hm
  have hm4 : (S.pullback z hz).IsEuclideanCompatibleMetric (MetricSpace.induced z hz m) :=
    AngleSpace.isEuclideanCompatibleMetric_pullback hm z hz
  have hiff :=
    (exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac (Fintype.card_fin 4)
      (S.pullback z hz) (AngleSpace.isEuclidean_pullback heuc z hz)
      ((AngleSpace.pullback_between S z hz 0 1 2).mpr habc)
      (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)
      (fun h ↦ hnd_ab ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd_ac ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd_bc ((AngleSpace.pullback_collinear_iff hz).mp h))).1
  have hsac4 := hiff.mp ⟨MetricSpace.induced z hz m, hm4⟩
  rw [satisfiesSecondAxiomOfCollinearity_iff] at hsac4
  have hres := hsac4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((AngleSpace.pullback_between S z hz 0 1 2).mpr habc)
    (fun h ↦ hnd_ab ((AngleSpace.pullback_collinear_iff hz).mp h))
    (fun h ↦ hnd_ac ((AngleSpace.pullback_collinear_iff hz).mp h))
    (fun h ↦ hnd_bc ((AngleSpace.pullback_collinear_iff hz).mp h))
  simpa only [AngleSpace.pullback_angle, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using hres

/-- **Necessity of `(C)` (`SatisfiesTetragonMetrizability`)**: every angle space admitting a
Euclidean-compatible metric satisfies the tetragon metrizability conditions. -/
theorem satisfiesTetragonMetrizability_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    SatisfiesTetragonMetrizability S := by
  rw [satisfiesTetragonMetrizability_iff]
  intro a b c d hab hac had hbc hbd hcd habc habd hacd hbcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tetragonVertexCondition_of_isEuclideanCompatible hm hbc hbd hab.symm hcd hac.symm
      had.symm (fun h ↦ habc h.perm_312) (fun h ↦ hacd h.perm_312) (fun h ↦ habd h.perm_312)
  · exact tetragonVertexCondition_of_isEuclideanCompatible hm hac had hab hcd hbc.symm hbd.symm
      (fun h ↦ habc h.perm_132) (fun h ↦ hbcd h.perm_312) (fun h ↦ habd h.perm_132)
  · exact tetragonVertexCondition_of_isEuclideanCompatible hm hab had hac hbd hbc hcd.symm
      habc (fun h ↦ hbcd h.perm_132) (fun h ↦ hacd h.perm_132)
  · exact tetragonVertexCondition_of_isEuclideanCompatible hm hab hac had hbc hbd hcd
      habd hbcd hacd

/-- **Necessity of `(D)` (`SatisfiesGlobalCompatibility`)**: every angle space admitting a
Euclidean-compatible metric satisfies Global Compatibility form `(ii)`. -/
theorem satisfiesGlobalCompatibilityII_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    SatisfiesGlobalCompatibility S :=
  satisfiesGlobalCompatibilityII_iff.mpr
    ⟨fun _ hx ↦ pentagonCondition_of_isEuclideanCompatible hm hx,
     fun _ hx ↦ hexagonCondition_of_isEuclideanCompatible hm hx⟩

/-- **Necessity of `(D)` form `(i)`**: every angle space admitting a Euclidean-compatible metric
satisfies Global Compatibility form `(i)`. -/
theorem satisfiesGlobalCompatibilityI_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    SatisfiesGlobalCompatibilityI S :=
  satisfiesGlobalCompatibilityI_of_ec
    (isEuclidean_of_isEuclideanCompatible hm)
    (satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible hm)
    (satisfiesTetragonMetrizability_of_isEuclideanCompatible hm)

end Necessity

/-! ### Intrinsic Compatibility Characterization -/

section MainTheorem

private lemma collinear_pair_share_two {X : Type*} {S : Metric.AngleSpace X}
    {p₁ p₂ p₃ q₁ q₂ q₃ x y z u v : X}
    (hp : S.Collinear p₁ p₂ p₃) (hq : S.Collinear q₁ q₂ q₃) (huv : u ≠ v)
    (huP : u ∈ ({p₁, p₂, p₃} : Set X)) (huQ : u ∈ ({q₁, q₂, q₃} : Set X))
    (hvP : v ∈ ({p₁, p₂, p₃} : Set X)) (hvQ : v ∈ ({q₁, q₂, q₃} : Set X))
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxU : x ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X))
    (hyU : y ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X))
    (hzU : z ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X)) :
    S.Collinear x y z := by
  have unpack : ∀ {a b c : X}, S.Collinear a b c →
      ∃ r₁ r₂ r₃ : X, S.between r₁ r₂ r₃ ∧ ({r₁, r₂, r₃} : Set X) = {a, b, c} := by
    intro a b c hc
    rcases S.collinear_iff.mp hc with h | h | h
    · exact ⟨b, a, c, h, by ext t; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨a, b, c, h, rfl⟩
    · exact ⟨a, c, b, h, by ext t; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  obtain ⟨r₁, r₂, r₃, hr, hrset⟩ := unpack hp
  obtain ⟨s₁, s₂, s₃, hs, hsset⟩ := unpack hq
  have liftU : ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X) ⊆ {r₁, r₂, r₃, s₁, s₂, s₃} := by
    intro t ht
    have ht' : t ∈ ({p₁, p₂, p₃} : Set X) ∨ t ∈ ({q₁, q₂, q₃} : Set X) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    rcases ht' with htP | htQ
    · rw [← hrset] at htP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htP ⊢; tauto
    · rw [← hsset] at htQ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htQ ⊢; tauto
  exact (S.collinear_def _ _ _).mpr
    (S.isStrongBetweenness.strong_trans hr hs u v huv
      (hrset.symm ▸ huP) (hsset.symm ▸ huQ) (hrset.symm ▸ hvP) (hsset.symm ▸ hvQ)
      x y z hxy hyz hxz (liftU hxU) (liftU hyU) (liftU hzU))

private lemma collinear_of_mem_collinear_triple {X : Type*} {S : Metric.AngleSpace X}
    {p q r x y z : X} (hc : S.Collinear p q r) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : x = p ∨ x = q ∨ x = r) (hy : y = p ∨ y = q ∨ y = r)
    (hz : z = p ∨ z = q ∨ z = r) :
    S.Collinear x y z := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | exact hc | exact hc.perm_132 | exact hc.perm_213 | exact hc.perm_231
    | exact hc.perm_312 | exact hc.perm_321

private lemma notAllCollinear4_base_iff_not_onLine {X : Type*} {S : Metric.AngleSpace X}
    {A B U V : X} (hAB : A ≠ B) (_hUV : U ≠ V) :
    NotAllCollinear4 S A B U V ↔
      ¬ ((U = A ∨ U = B ∨ S.Collinear A B U) ∧ (V = A ∨ V = B ∨ S.Collinear A B V)) := by
  constructor
  · rintro hnot ⟨hU, hV⟩
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩ := notAllCollinear4_iff.mp hnot
    have not_pair : ∀ {W : X}, U = A ∨ U = B → V = A ∨ V = B → False := by
      intro _ hu hv
      have sub2 : ∀ t ∈ ({A, B, U, V} : Set X), t = A ∨ t = B := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> tauto
      rcases sub2 x hx with rfl | rfl <;> rcases sub2 y hy with rfl | rfl <;>
        rcases sub2 z hz with rfl | rfl <;>
        first | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    have of_eq_pair : ∀ {W P : X}, (U = A ∨ U = B) ∧ V = W ∨ (V = A ∨ V = B) ∧ U = W →
        S.Collinear A B W → False := by
      intro W _ hcase hcol
      have sub3 : ∀ t ∈ ({A, B, U, V} : Set X), t = A ∨ t = B ∨ t = W := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases hcase with ⟨hu, rfl⟩ | ⟨hv, rfl⟩ <;> rcases ht with rfl | rfl | rfl | rfl <;> tauto
      exact hnd (collinear_of_mem_collinear_triple hcol hxy hyz hxz
        (sub3 x hx) (sub3 y hy) (sub3 z hz))
    rcases hU with hUA | hUB | hcolU <;> rcases hV with hVA | hVB | hcolV
    · exact not_pair (W := A) (Or.inl hUA) (Or.inl hVA)
    · exact not_pair (W := A) (Or.inl hUA) (Or.inr hVB)
    · exact of_eq_pair (P := A) (Or.inl ⟨Or.inl hUA, rfl⟩) hcolV
    · exact not_pair (W := A) (Or.inr hUB) (Or.inl hVA)
    · exact not_pair (W := A) (Or.inr hUB) (Or.inr hVB)
    · exact of_eq_pair (P := A) (Or.inl ⟨Or.inr hUB, rfl⟩) hcolV
    · exact of_eq_pair (P := A) (Or.inr ⟨Or.inl hVA, rfl⟩) hcolU
    · exact of_eq_pair (P := A) (Or.inr ⟨Or.inr hVB, rfl⟩) hcolU
    · exact hnd (strong_trans_four hAB hcolU hcolV x y z hx hy hz hxy hyz hxz)
  · intro hnot
    by_cases hU : U = A ∨ U = B ∨ S.Collinear A B U
    · have hV : ¬ (V = A ∨ V = B ∨ S.Collinear A B V) := fun hv ↦ hnot ⟨hU, hv⟩
      push Not at hV
      exact notAllCollinear4_of_not_collinear (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr rfl))) hAB hV.2.1.symm hV.1.symm hV.2.2
    · push Not at hU
      exact notAllCollinear4_of_triple hAB hU.2.1.symm hU.1.symm hU.2.2

private lemma not_collinear_of_onLine_pair_offLine {X : Type*} {S : Metric.AngleSpace X}
    {A B U V Z : X} (hAB : A ≠ B) (hUV : U ≠ V)
    (hU : U = A ∨ U = B ∨ S.Collinear A B U)
    (hV : V = A ∨ V = B ∨ S.Collinear A B V)
    (hZ : ¬ (Z = A ∨ Z = B ∨ S.Collinear A B Z)) :
    ¬ S.Collinear U V Z := by
  intro hcol_uvz
  push Not at hZ
  rcases hZ with ⟨hZA, hZB, hndABZ⟩
  obtain ⟨_, hVZ, hUZ⟩ := hcol_uvz.pairwise_ne
  rcases hU with rfl | rfl | hcolU <;> rcases hV with rfl | rfl | hcolV
  · exact absurd rfl hUV
  · exact hndABZ hcol_uvz
  · obtain ⟨_, hBV, hAV⟩ := hcolV.pairwise_ne
    exact hndABZ (collinear_pair_share_two hcolV hcol_uvz hAV (Or.inl rfl) (Or.inl rfl)
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hAB hZB.symm hZA.symm
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · exact hndABZ hcol_uvz.perm_213
  · exact absurd rfl hUV
  · obtain ⟨_, hBV, hAV⟩ := hcolV.pairwise_ne
    exact hndABZ (collinear_pair_share_two hcolV hcol_uvz hBV (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hAB hZB.symm hZA.symm
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · obtain ⟨_, hBU, hAU⟩ := hcolU.pairwise_ne
    exact hndABZ (collinear_pair_share_two hcolU hcol_uvz hAU (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) (Or.inl rfl) hAB hZB.symm hZA.symm
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · obtain ⟨_, hBU, hAU⟩ := hcolU.pairwise_ne
    exact hndABZ (collinear_pair_share_two hcolU hcol_uvz hBU (Or.inr (Or.inl rfl))
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hAB hZB.symm hZA.symm
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · obtain ⟨_, hBU, hAU⟩ := hcolU.pairwise_ne
    obtain ⟨_, hBV, hAV⟩ := hcolV.pairwise_ne
    have hAUV : S.Collinear A U V := strong_trans_four hAB hcolU hcolV A U V
      (by simp) (by simp) (by simp) hAU hUV hAV
    have hAUZ : S.Collinear A U Z := collinear_pair_share_two hAUV hcol_uvz hUV
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      hAU hUZ hZA.symm (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    exact hndABZ (collinear_pair_share_two hcolU hAUZ hAU (Or.inl rfl) (Or.inl rfl)
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hAB hZB.symm hZA.symm
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma fin6_inj_of_card_six {X : Type*} [DecidableEq X]
    {a b c d e f : X} (h6 : ({a, b, c, d, e, f} : Finset X).card = 6) :
    Function.Injective ![a, b, c, d, e, f] := by
  let y : Fin 6 → X := ![a, b, c, d, e, f]
  have hImg : Finset.image y Finset.univ = ({a, b, c, d, e, f} : Finset X) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
      or_false, Finset.mem_insert, Finset.mem_singleton, y]
    tauto
  intro i j hij
  by_contra hne
  have hsub : Finset.image y Finset.univ ⊆ Finset.image y (Finset.univ.erase i) := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    by_cases hki : k = i
    · subst hki
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, hij.symm⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩, rfl⟩
  have hle : ({a, b, c, d, e, f} : Finset X).card ≤ (Finset.univ.erase i).card := by
    rw [← hImg]; exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have he : (Finset.univ.erase i : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

private lemma exists_metric_of_finset_le5 {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {F : Finset X} (hF5 : F.card ≤ 5)
    (hne : ∃ a b c : X, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ S.Collinear a b c) :
    ∃ (z : Fin F.card → X) (hz : Function.Injective z) (m : MetricSpace (Fin F.card)),
      (S.pullback z hz).IsEuclideanCompatibleMetric m ∧ ∀ t ∈ F, t ∈ Set.range z := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hnd⟩ := hne
  have hcard3 : 3 ≤ F.card := by
    have hsub : ({a, b, c} : Finset X) ⊆ F := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, hbc]
    exact h3 ▸ Finset.card_le_card hsub
  let k := F.card
  let e : Fin k ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let z : Fin k → X := fun i ↦ (e i).1
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  have mem_z : ∀ t ∈ F, t ∈ Set.range z := fun t ht ↦
    ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩
  obtain ⟨ia, hia⟩ := mem_z a ha
  obtain ⟨ib, hib⟩ := mem_z b hb
  obtain ⟨ic, hic⟩ := mem_z c hc
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with hk3 | hk4 | hk5
  · let e3 : Fin 3 ≃ Fin k := (Fin.castOrderIso hk3).toEquiv.symm
    have he3 : Function.Injective (z ∘ e3) := hz.comp e3.injective
    obtain ⟨m3, hm3⟩ := exists_euclideanCompatible_metric_trigon
      (by decide : Fintype.card (Fin 3) = 3)
      (S.pullback (z ∘ e3) he3) (AngleSpace.isEuclidean_pullback heuc (z ∘ e3) he3)
    have hcomp : (z ∘ e3) ∘ e3.symm = z := by ext i; simp
    exact ⟨z, hz, MetricSpace.induced e3.symm e3.symm.injective m3,
      isEuclideanCompatibleMetric_pullback_eq e3.symm.injective he3 hz hcomp hm3, mem_z⟩
  · let e4 : Fin 4 ≃ Fin k := (Fin.castOrderIso hk4).toEquiv.symm
    have he4 : Function.Injective (z ∘ e4) := hz.comp e4.injective
    have hnot4 : ∃ p q r : Fin 4, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
        ¬ S.Collinear ((z ∘ e4) p) ((z ∘ e4) q) ((z ∘ e4) r) :=
      ⟨e4.symm ia, e4.symm ib, e4.symm ic,
        fun h ↦ hab (hia.symm.trans ((congrArg z (e4.symm.injective h)).trans hib)),
        fun h ↦ hbc (hib.symm.trans ((congrArg z (e4.symm.injective h)).trans hic)),
        fun h ↦ hac (hia.symm.trans ((congrArg z (e4.symm.injective h)).trans hic)),
        by dsimp only [Function.comp_apply]
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
             hia, hib, hic]
           exact hnd⟩
    obtain ⟨⟨m4, hm4⟩, _⟩ := exists_unique_metric_fin4_of_not_all_collinear heuc hsac hmet he4 hnot4
    have hcomp : (z ∘ e4) ∘ e4.symm = z := by ext i; simp
    exact ⟨z, hz, MetricSpace.induced e4.symm e4.symm.injective m4,
      isEuclideanCompatibleMetric_pullback_eq e4.symm.injective he4 hz hcomp hm4, mem_z⟩
  · let e5 : Fin 5 ≃ Fin k := (Fin.castOrderIso hk5).toEquiv.symm
    have he5 : Function.Injective (z ∘ e5) := hz.comp e5.injective
    have hnot5 : ∃ p q r : Fin 5, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
        ¬ S.Collinear ((z ∘ e5) p) ((z ∘ e5) q) ((z ∘ e5) r) :=
      ⟨e5.symm ia, e5.symm ib, e5.symm ic,
        fun h ↦ hab (hia.symm.trans ((congrArg z (e5.symm.injective h)).trans hib)),
        fun h ↦ hbc (hib.symm.trans ((congrArg z (e5.symm.injective h)).trans hic)),
        fun h ↦ hac (hia.symm.trans ((congrArg z (e5.symm.injective h)).trans hic)),
        by dsimp only [Function.comp_apply]
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
             hia, hib, hic]
           exact hnd⟩
    obtain ⟨m5, hm5⟩ := exists_metric_fin5 heuc hsac hmet he5
    have hcomp : (z ∘ e5) ∘ e5.symm = z := by ext i; simp
    exact ⟨z, hz, MetricSpace.induced e5.symm e5.symm.injective m5,
      isEuclideanCompatibleMetric_pullback_eq e5.symm.injective he5 hz hcomp hm5, mem_z⟩

/-- **Intrinsic characterization of Euclidean-compatible metrics (,
`manuscript.tex:380-595`)**: any **non-trivial** angle space `S` admits a Euclidean-compatible
metric if and only if it satisfies `S.IsEuclidean`, `SatisfiesSecondAxiomOfCollinearity S`,
`SatisfiesTetragonMetrizability S`, and `SatisfiesGlobalCompatibility S`; and whenever a compatible
metric exists, it is unique up to a positive constant factor. -/
theorem exists_euclideanCompatible_metric_iff_of_isNonTrivial {X : Type*}
    {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial) :
    ((∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      S.IsEuclidean ∧
      SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S ∧
      SatisfiesGlobalCompatibility S) ∧
    (∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y) := by
  classical
  obtain ⟨A, B, R₀, hAB, hBR₀, hAR₀, hnd_ABR⟩ := (AngleSpace.isNonTrivial_def S).mp hnt
  let onLine : X → Prop := fun Z ↦ Z = A ∨ Z = B ∨ S.Collinear A B Z
  have hnot_R₀ : ¬ onLine R₀ := fun h ↦ by
    rcases h with rfl | rfl | hc
    · exact hAR₀ rfl
    · exact hBR₀ rfl
    · exact hnd_ABR hc
  have hnot_onLine_pair : ∀ {U V : X}, U ≠ V → onLine U → onLine V →
      ¬ S.Collinear U V R₀ ∧ NotAllCollinear4 S A R₀ U V := by
    intro U V hUV hU hV
    have hnd := not_collinear_of_onLine_pair_offLine hAB hUV hU hV hnot_R₀
    have hUR₀ : U ≠ R₀ := fun h ↦ hnot_R₀ (h ▸ hU)
    have hVR₀ : V ≠ R₀ := fun h ↦ hnot_R₀ (h ▸ hV)
    exact ⟨hnd, notAllCollinear4_of_not_collinear (Or.inr (Or.inr (Or.inl rfl)))
      (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hUV hVR₀ hUR₀ hnd⟩
  have hnot_ABR_base : NotAllCollinear4 S A B A R₀ :=
    notAllCollinear4_of_not_collinear (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inr rfl))) hAB hBR₀ hAR₀ hnd_ABR
  have hiff : (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      S.IsEuclidean ∧ SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S ∧ SatisfiesGlobalCompatibility S := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨isEuclidean_of_isEuclideanCompatible hm,
        satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible hm,
        satisfiesTetragonMetrizability_of_isEuclideanCompatible hm,
        satisfiesGlobalCompatibilityII_of_isEuclideanCompatible hm⟩
    · rintro ⟨heuc, hsac, hmet, _⟩
      let lam0 : ℝ := propagatedDist S A B 1 A R₀
      have hlam0_pos : 0 < lam0 :=
        propagatedDist_pos heuc hsac hmet hAB hAR₀ hnot_ABR_base zero_lt_one
      let d : X → X → ℝ := fun P Q ↦
        if P = Q then 0
        else if NotAllCollinear4 S A B P Q then propagatedDist S A B 1 P Q
        else propagatedDist S A R₀ lam0 P Q
      have hd_self : ∀ P : X, d P P = 0 := fun P ↦ by simp [d]
      have hd_pos : ∀ P Q : X, P ≠ Q → 0 < d P Q := fun P Q hPQ ↦ by
        simp only [d, ite_eq_right_of_eq_false _ _ (eq_false hPQ)]
        split_ifs with hnot
        · exact propagatedDist_pos heuc hsac hmet hAB hPQ hnot zero_lt_one
        · have hpair : onLine P ∧ onLine Q := by
            by_contra hn
            exact hnot ((notAllCollinear4_base_iff_not_onLine hAB hPQ).mpr hn)
          exact propagatedDist_pos heuc hsac hmet hAR₀ hPQ
            (hnot_onLine_pair hPQ hpair.1 hpair.2).2 hlam0_pos
      have hd_comm : ∀ P Q : X, d P Q = d Q P := fun P Q ↦ by
        by_cases hPQ : P = Q
        · subst hPQ; rfl
        have hQP : Q ≠ P := Ne.symm hPQ
        simp only [d, ite_eq_right_of_eq_false _ _ (eq_false hPQ),
          ite_eq_right_of_eq_false _ _ (eq_false hQP)]
        have hswap : NotAllCollinear4 S A B P Q ↔ NotAllCollinear4 S A B Q P :=
          notAllCollinear4_swap_target
        split_ifs with h1 h2 h2
        · exact propagatedDist_symm heuc hsac hmet hAB hPQ h1 1
        · exact absurd (hswap.mp h1) h2
        · exact absurd (hswap.mpr h2) h1
        · have hpair : onLine P ∧ onLine Q := by
            by_contra hn
            exact h1 ((notAllCollinear4_base_iff_not_onLine hAB hPQ).mpr hn)
          exact propagatedDist_symm heuc hsac hmet hAR₀ hPQ
            (hnot_onLine_pair hPQ hpair.1 hpair.2).2 lam0
      have d_eq_base : ∀ {n : ℕ} {z : Fin n → X} {hz : Function.Injective z}
          {m : MetricSpace (Fin n)} (hm : (S.pullback z hz).IsEuclideanCompatibleMetric m)
          {iA iB : Fin n} (hiA : z iA = A) (hiB : z iB = B)
          (hdAB : @dist (Fin n) m.toDist iA iB = 1)
          {iU iV : Fin n} (hUV : z iU ≠ z iV) (hnot : NotAllCollinear4 S A B (z iU) (z iV)),
          d (z iU) (z iV) = @dist (Fin n) m.toDist iU iV := by
        intro n z hz m hm iA iB hiA hiB hdAB iU iV hUV hnot
        simp only [d, ite_eq_right_of_eq_false _ _ (eq_false hUV),
          ite_eq_left_of_eq_true _ _ (eq_true hnot)]
        have hiAB : iA ≠ iB := fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB))
        have hiUV : iU ≠ iV := fun h ↦ hUV (congrArg z h)
        have hnot_z : NotAllCollinear4 (S.pullback z hz) iA iB iU iV :=
          (notAllCollinear4_pullback_iff hz).mpr (by simpa only [hiA, hiB] using hnot)
        have hratio := propagatedDist_eq_dist_of_isEuclideanCompatible hm hiAB (Or.inr hnot_z)
          (C := iU) (D := iV)
        rw [propagatedDist_pullback, hiA, hiB, hdAB] at hratio
        exact hratio.symm
      have hd_AR0_eq : ∀ {n : ℕ} {z : Fin n → X} {hz : Function.Injective z}
          {m : MetricSpace (Fin n)} (hm : (S.pullback z hz).IsEuclideanCompatibleMetric m)
          {iA iB iR : Fin n} (hiA : z iA = A) (hiB : z iB = B) (hiR : z iR = R₀)
          (hdAB : @dist (Fin n) m.toDist iA iB = 1),
          @dist (Fin n) m.toDist iA iR = lam0 := by
        intro n z hz m hm iA iB iR hiA hiB hiR hdAB
        have hiAB : iA ≠ iB := fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB))
        have hnot_z : NotAllCollinear4 (S.pullback z hz) iA iB iA iR :=
          (notAllCollinear4_pullback_iff hz).mpr (by simpa only [hiA, hiB, hiR] using hnot_ABR_base)
        have hratio := propagatedDist_eq_dist_of_isEuclideanCompatible hm hiAB (Or.inr hnot_z)
          (C := iA) (D := iR)
        rw [propagatedDist_pullback, hiA, hiB, hiR, hdAB] at hratio
        exact hratio
      have d_eq_alt : ∀ {n : ℕ} {z : Fin n → X} {hz : Function.Injective z}
          {m : MetricSpace (Fin n)} (hm : (S.pullback z hz).IsEuclideanCompatibleMetric m)
          {iA iR : Fin n} (hiA : z iA = A) (hiR : z iR = R₀)
          (hdAR : @dist (Fin n) m.toDist iA iR = lam0)
          {iU iV : Fin n} (hUV : z iU ≠ z iV) (hU : onLine (z iU)) (hV : onLine (z iV)),
          d (z iU) (z iV) = @dist (Fin n) m.toDist iU iV := by
        intro n z hz m hm iA iR hiA hiR hdAR iU iV hUV hU hV
        have hnot_ab : ¬ NotAllCollinear4 S A B (z iU) (z iV) := fun h ↦
          (notAllCollinear4_base_iff_not_onLine hAB hUV).mp h ⟨hU, hV⟩
        simp only [d, ite_eq_right_of_eq_false _ _ (eq_false hUV),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_ab)]
        have hiAR : iA ≠ iR := fun h ↦ hAR₀ (hiA.symm.trans ((congrArg z h).trans hiR))
        have hnot_z : NotAllCollinear4 (S.pullback z hz) iA iR iU iV :=
          (notAllCollinear4_pullback_iff hz).mpr
            (by simpa only [hiA, hiR] using (hnot_onLine_pair hUV hU hV).2)
        have hratio := propagatedDist_eq_dist_of_isEuclideanCompatible hm hiAR (Or.inr hnot_z)
          (C := iU) (D := iV)
        rw [propagatedDist_pullback, hiA, hiR, hdAR] at hratio
        exact hratio.symm
      have hd_triple_two_on : ∀ {U V W : X}, U ≠ V → V ≠ W → U ≠ W →
          onLine U → onLine V → ¬ onLine W →
          ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![U, V, W]),
            (S.pullback ![U, V, W] hinj').IsEuclideanCompatibleMetric m3 ∧
            d U V = @dist (Fin 3) m3.toDist 0 1 ∧
            d V W = @dist (Fin 3) m3.toDist 1 2 ∧
            d U W = @dist (Fin 3) m3.toDist 0 2 := by
        intro U V W hUV hVW hUW hU hV hW
        let F : Finset X := {A, R₀, B, U, W, V}
        have hmem_A : A ∈ F := by simp [F]
        have hmem_R₀ : R₀ ∈ F := by simp [F]
        have hmem_B : B ∈ F := by simp [F]
        have hmem_U : U ∈ F := by simp [F]
        have hmem_W : W ∈ F := by simp [F]
        have hmem_V : V ∈ F := by simp [F]
        have hcard_le6 : F.card ≤ 6 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))))
        have hex_m : ∃ (k : ℕ) (z : Fin k → X) (hz : Function.Injective z)
            (m : MetricSpace (Fin k)), (S.pullback z hz).IsEuclideanCompatibleMetric m ∧
            A ∈ Set.range z ∧ B ∈ Set.range z ∧ R₀ ∈ Set.range z ∧
            U ∈ Set.range z ∧ V ∈ Set.range z ∧ W ∈ Set.range z := by
          by_cases hF5 : F.card ≤ 5
          · obtain ⟨z, hz, m, hm, hrange⟩ := exists_metric_of_finset_le5 heuc hsac hmet hF5
              ⟨A, B, R₀, hmem_A, hmem_B, hmem_R₀, hAB, hBR₀, hAR₀, hnd_ABR⟩
            exact ⟨F.card, z, hz, m, hm, hrange A hmem_A, hrange B hmem_B, hrange R₀ hmem_R₀,
              hrange U hmem_U, hrange V hmem_V, hrange W hmem_W⟩
          · have hF6 : F.card = 6 := by omega
            let y6 : Fin 6 → X := ![A, R₀, B, U, W, V]
            have hy6 : Function.Injective y6 := fin6_inj_of_card_six hF6
            obtain ⟨m6, hm6⟩ := exists_metric_fin6 heuc hsac hmet hy6
            exact ⟨6, y6, hy6, m6, hm6, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩,
              ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩⟩
        obtain ⟨k, z, hz, mk, hmk, ⟨iA, hiA⟩, ⟨iB, hiB⟩, ⟨iR, hiR⟩,
          ⟨iU, hiU⟩, ⟨iV, hiV⟩, ⟨iW, hiW⟩⟩ := hex_m
        have hiAB : iA ≠ iB := fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB))
        obtain ⟨mk', hmk', hAB1⟩ := pullback_metric_unit_edge hz ⟨mk, hmk⟩ iA iB hiAB
        have hAR_lam0 := hd_AR0_eq hmk' hiA hiB hiR hAB1
        have hnot_VW : NotAllCollinear4 S A B (z iV) (z iW) :=
          (notAllCollinear4_base_iff_not_onLine hAB (by rwa [hiV, hiW])).mpr
            (fun h ↦ hW (hiW ▸ h.2))
        have hnot_UW : NotAllCollinear4 S A B (z iU) (z iW) :=
          (notAllCollinear4_base_iff_not_onLine hAB (by rwa [hiU, hiW])).mpr
            (fun h ↦ hW (hiW ▸ h.2))
        have hm_UV : d (z iU) (z iV) = @dist (Fin k) mk'.toDist iU iV :=
          d_eq_alt hmk' hiA hiR hAR_lam0 (by rwa [hiU, hiV]) (hiU ▸ hU) (hiV ▸ hV)
        have hm_VW : d (z iV) (z iW) = @dist (Fin k) mk'.toDist iV iW :=
          d_eq_base hmk' hiA hiB hAB1 (by rwa [hiV, hiW]) hnot_VW
        have hm_UW : d (z iU) (z iW) = @dist (Fin k) mk'.toDist iU iW :=
          d_eq_base hmk' hiA hiB hAB1 (by rwa [hiU, hiW]) hnot_UW
        rw [hiU, hiV] at hm_UV
        rw [hiV, hiW] at hm_VW
        rw [hiU, hiW] at hm_UW
        have induced_fin3_of_triple : ∀ {k' : ℕ} {z' : Fin k' → X}
            {hz' : Function.Injective z'} {mk'' : MetricSpace (Fin k')}
            (hmk'' : (S.pullback z' hz').IsEuclideanCompatibleMetric mk'')
            {P' Q' R' : X} (hPQ' : P' ≠ Q') (hQR' : Q' ≠ R') (hPR' : P' ≠ R')
            {iP' iQ' iR' : Fin k'} (hiP' : z' iP' = P') (hiQ' : z' iQ' = Q') (hiR' : z' iR' = R')
            (hmPQ' : d P' Q' = @dist (Fin k') mk''.toDist iP' iQ')
            (hmQR' : d Q' R' = @dist (Fin k') mk''.toDist iQ' iR')
            (hmPR' : d P' R' = @dist (Fin k') mk''.toDist iP' iR'),
            ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![P', Q', R']),
              (S.pullback ![P', Q', R'] hinj').IsEuclideanCompatibleMetric m3 ∧
              d P' Q' = @dist (Fin 3) m3.toDist 0 1 ∧
              d Q' R' = @dist (Fin 3) m3.toDist 1 2 ∧
              d P' R' = @dist (Fin 3) m3.toDist 0 2 := by
          intro k' z' hz' mk'' hmk'' P' Q' R' hPQ' hQR' hPR' iP' iQ' iR' hiP' hiQ' hiR'
            hmPQ' hmQR' hmPR'
          have hiPQ' : iP' ≠ iQ' := fun h ↦ hPQ' (hiP'.symm.trans ((congrArg z' h).trans hiQ'))
          have hiQR' : iQ' ≠ iR' := fun h ↦ hQR' (hiQ'.symm.trans ((congrArg z' h).trans hiR'))
          have hiPR' : iP' ≠ iR' := fun h ↦ hPR' (hiP'.symm.trans ((congrArg z' h).trans hiR'))
          let f3 : Fin 3 → Fin k' := ![iP', iQ', iR']
          have hf3 : Function.Injective f3 := by
            intro p q hpq; fin_cases p <;> fin_cases q <;>
              first | rfl | exact absurd hpq hiPQ' | exact absurd hpq hiPQ'.symm |
                exact absurd hpq hiQR' | exact absurd hpq hiQR'.symm |
                exact absurd hpq hiPR' | exact absurd hpq hiPR'.symm
          have hcomp : z' ∘ f3 = ![P', Q', R'] := by
            ext p; fin_cases p <;> simp [f3, hiP', hiQ', hiR']
          have hinj' : Function.Injective ![P', Q', R'] := hcomp ▸ hz'.comp hf3
          exact ⟨MetricSpace.induced f3 hf3 mk'', hinj',
            isEuclideanCompatibleMetric_pullback_eq hf3 hz' hinj' hcomp hmk'',
            hmPQ', hmQR', hmPR'⟩
        exact induced_fin3_of_triple hmk' hUV hVW hUW hiU hiV hiW hm_UV hm_VW hm_UW
      have induced_fin3_of_triple : ∀ {k : ℕ} {z : Fin k → X}
          {hz : Function.Injective z} {mk : MetricSpace (Fin k)}
          (hmk : (S.pullback z hz).IsEuclideanCompatibleMetric mk)
          {U V W : X} (hUV : U ≠ V) (hVW : V ≠ W) (hUW : U ≠ W)
          {iU iV iW : Fin k} (hiU : z iU = U) (hiV : z iV = V) (hiW : z iW = W)
          (hmUV : d U V = @dist (Fin k) mk.toDist iU iV)
          (hmVW : d V W = @dist (Fin k) mk.toDist iV iW)
          (hmUW : d U W = @dist (Fin k) mk.toDist iU iW),
          ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![U, V, W]),
            (S.pullback ![U, V, W] hinj').IsEuclideanCompatibleMetric m3 ∧
            d U V = @dist (Fin 3) m3.toDist 0 1 ∧
            d V W = @dist (Fin 3) m3.toDist 1 2 ∧
            d U W = @dist (Fin 3) m3.toDist 0 2 := by
        intro k z hz mk hmk U V W hUV hVW hUW iU iV iW hiU hiV hiW hmUV hmVW hmUW
        have hiUV : iU ≠ iV := fun h ↦ hUV (hiU.symm.trans ((congrArg z h).trans hiV))
        have hiVW : iV ≠ iW := fun h ↦ hVW (hiV.symm.trans ((congrArg z h).trans hiW))
        have hiUW : iU ≠ iW := fun h ↦ hUW (hiU.symm.trans ((congrArg z h).trans hiW))
        let f3 : Fin 3 → Fin k := ![iU, iV, iW]
        have hf3 : Function.Injective f3 := by
          intro p q hpq; fin_cases p <;> fin_cases q <;>
            first | rfl | exact absurd hpq hiUV | exact absurd hpq hiUV.symm |
              exact absurd hpq hiVW | exact absurd hpq hiVW.symm |
              exact absurd hpq hiUW | exact absurd hpq hiUW.symm
        have hcomp : z ∘ f3 = ![U, V, W] := by
          ext p; fin_cases p <;> simp [f3, hiU, hiV, hiW]
        have hinj' : Function.Injective ![U, V, W] := hcomp ▸ hz.comp hf3
        exact ⟨MetricSpace.induced f3 hf3 mk, hinj',
          isEuclideanCompatibleMetric_pullback_eq hf3 hz hinj' hcomp hmk,
          hmUV, hmVW, hmUW⟩
      have hd_triple : ∀ {P Q R : X}, P ≠ Q → Q ≠ R → P ≠ R →
          ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![P, Q, R]),
            (S.pullback ![P, Q, R] hinj').IsEuclideanCompatibleMetric m3 ∧
            d P Q = @dist (Fin 3) m3.toDist 0 1 ∧
            d Q R = @dist (Fin 3) m3.toDist 1 2 ∧
            d P R = @dist (Fin 3) m3.toDist 0 2 := by
        intro P Q R hPQ hQR hPR
        by_cases hPQ_on : onLine P ∧ onLine Q
        · by_cases hR_on : onLine R
          · let F : Finset X := {A, R₀, P, Q, R}
            have hmem_A : A ∈ F := by simp [F]
            have hmem_R₀ : R₀ ∈ F := by simp [F]
            have hmem_P : P ∈ F := by simp [F]
            have hmem_Q : Q ∈ F := by simp [F]
            have hmem_R : R ∈ F := by simp [F]
            have hF5 : F.card ≤ 5 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))
            have hPR₀ : P ≠ R₀ := fun h ↦ hnot_R₀ (h ▸ hPQ_on.1)
            have hQR₀ : Q ≠ R₀ := fun h ↦ hnot_R₀ (h ▸ hPQ_on.2)
            have hnd_PQR₀ : ¬ S.Collinear P Q R₀ :=
              not_collinear_of_onLine_pair_offLine hAB hPQ hPQ_on.1 hPQ_on.2 hnot_R₀
            obtain ⟨z, hz, mk, hmk, hrange⟩ := exists_metric_of_finset_le5 heuc hsac hmet hF5
              ⟨P, Q, R₀, hmem_P, hmem_Q, hmem_R₀, hPQ, hQR₀, hPR₀, hnd_PQR₀⟩
            obtain ⟨iA, hiA⟩ := hrange A hmem_A
            obtain ⟨iR₀, hiR₀⟩ := hrange R₀ hmem_R₀
            obtain ⟨iP, hiP⟩ := hrange P hmem_P
            obtain ⟨iQ, hiQ⟩ := hrange Q hmem_Q
            obtain ⟨iR, hiR⟩ := hrange R hmem_R
            have hiAR₀ : iA ≠ iR₀ := fun h ↦ hAR₀ (hiA.symm.trans ((congrArg z h).trans hiR₀))
            obtain ⟨mk', hmk', hAR_lam0⟩ :=
              pullback_metric_match_edge hz ⟨mk, hmk⟩ iA iR₀ hiAR₀ hlam0_pos
            have hm_PQ : d P Q = @dist (Fin F.card) mk'.toDist iP iQ := by
              have h := d_eq_alt hmk' hiA hiR₀ hAR_lam0 (by rwa [hiP, hiQ])
                (hiP ▸ hPQ_on.1) (hiQ ▸ hPQ_on.2)
              rwa [hiP, hiQ] at h
            have hm_QR : d Q R = @dist (Fin F.card) mk'.toDist iQ iR := by
              have h := d_eq_alt hmk' hiA hiR₀ hAR_lam0 (by rwa [hiQ, hiR])
                (hiQ ▸ hPQ_on.2) (hiR ▸ hR_on)
              rwa [hiQ, hiR] at h
            have hm_PR : d P R = @dist (Fin F.card) mk'.toDist iP iR := by
              have h := d_eq_alt hmk' hiA hiR₀ hAR_lam0 (by rwa [hiP, hiR])
                (hiP ▸ hPQ_on.1) (hiR ▸ hR_on)
              rwa [hiP, hiR] at h
            exact induced_fin3_of_triple hmk' hPQ hQR hPR hiP hiQ hiR hm_PQ hm_QR hm_PR
          · exact hd_triple_two_on hPQ hQR hPR hPQ_on.1 hPQ_on.2 hR_on
        · by_cases hPR_on : onLine P ∧ onLine R
          · have hQ_not : ¬ onLine Q := fun hq ↦ hPQ_on ⟨hPR_on.1, hq⟩
            obtain ⟨m3, hinj, hm3, hPR_m, hRQ_m, hPQ_m⟩ :=
              hd_triple_two_on hPR hQR.symm hPQ hPR_on.1 hPR_on.2 hQ_not
            have hQR_m : d Q R = @dist (Fin 3) m3.toDist 2 1 := by
              rw [hd_comm Q R, @dist_comm (Fin 3) m3.toPseudoMetricSpace 2 1]
              exact hRQ_m
            exact induced_fin3_of_triple hm3 hPQ hQR hPR rfl rfl rfl hPQ_m hQR_m hPR_m
          · by_cases hQR_on : onLine Q ∧ onLine R
            · have hP_not : ¬ onLine P := fun hp ↦ hPQ_on ⟨hp, hQR_on.1⟩
              obtain ⟨m3, hinj, hm3, hQR_m, hRP_m, hQP_m⟩ :=
                hd_triple_two_on hQR hPR.symm hPQ.symm hQR_on.1 hQR_on.2 hP_not
              have hPQ_m : d P Q = @dist (Fin 3) m3.toDist 2 0 := by
                rw [hd_comm P Q, @dist_comm (Fin 3) m3.toPseudoMetricSpace 2 0]
                exact hQP_m
              have hPR_m : d P R = @dist (Fin 3) m3.toDist 2 1 := by
                rw [hd_comm P R, @dist_comm (Fin 3) m3.toPseudoMetricSpace 2 1]
                exact hRP_m
              exact induced_fin3_of_triple hm3 hPQ hQR hPR rfl rfl rfl hPQ_m hQR_m hPR_m
            · let F : Finset X := {A, B, P, Q, R}
              have hmem_A : A ∈ F := by simp [F]
              have hmem_B : B ∈ F := by simp [F]
              have hmem_P : P ∈ F := by simp [F]
              have hmem_Q : Q ∈ F := by simp [F]
              have hmem_R : R ∈ F := by simp [F]
              have hF5 : F.card ≤ 5 :=
                (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))
              have hex_nd : ∃ Z : X, Z ∈ F ∧ B ≠ Z ∧ A ≠ Z ∧ ¬ S.Collinear A B Z := by
                by_cases hP : onLine P
                · have hQ_not : ¬ onLine Q := fun hq ↦ hPQ_on ⟨hP, hq⟩
                  dsimp only [onLine] at hQ_not
                  push Not at hQ_not
                  exact ⟨Q, hmem_Q, hQ_not.2.1.symm, hQ_not.1.symm, hQ_not.2.2⟩
                · dsimp only [onLine] at hP
                  push Not at hP
                  exact ⟨P, hmem_P, hP.2.1.symm, hP.1.symm, hP.2.2⟩
              obtain ⟨Z, hmem_Z, hBZ, hAZ, hnd_ABZ⟩ := hex_nd
              obtain ⟨z, hz, mk, hmk, hrange⟩ := exists_metric_of_finset_le5 heuc hsac hmet hF5
                ⟨A, B, Z, hmem_A, hmem_B, hmem_Z, hAB, hBZ, hAZ, hnd_ABZ⟩
              obtain ⟨iA, hiA⟩ := hrange A hmem_A
              obtain ⟨iB, hiB⟩ := hrange B hmem_B
              obtain ⟨iP, hiP⟩ := hrange P hmem_P
              obtain ⟨iQ, hiQ⟩ := hrange Q hmem_Q
              obtain ⟨iR, hiR⟩ := hrange R hmem_R
              have hiAB : iA ≠ iB := fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB))
              obtain ⟨mk', hmk', hAB1⟩ := pullback_metric_unit_edge hz ⟨mk, hmk⟩ iA iB hiAB
              have hnot_PQ : NotAllCollinear4 S A B P Q :=
                (notAllCollinear4_base_iff_not_onLine hAB hPQ).mpr hPQ_on
              have hnot_QR : NotAllCollinear4 S A B Q R :=
                (notAllCollinear4_base_iff_not_onLine hAB hQR).mpr hQR_on
              have hnot_PR : NotAllCollinear4 S A B P R :=
                (notAllCollinear4_base_iff_not_onLine hAB hPR).mpr hPR_on
              have hm_PQ : d P Q = @dist (Fin F.card) mk'.toDist iP iQ := by
                have h := d_eq_base hmk' hiA hiB hAB1 (iU := iP) (iV := iQ)
                  (by rwa [hiP, hiQ]) (by rwa [hiP, hiQ])
                rwa [hiP, hiQ] at h
              have hm_QR : d Q R = @dist (Fin F.card) mk'.toDist iQ iR := by
                have h := d_eq_base hmk' hiA hiB hAB1 (iU := iQ) (iV := iR)
                  (by rwa [hiQ, hiR]) (by rwa [hiQ, hiR])
                rwa [hiQ, hiR] at h
              have hm_PR : d P R = @dist (Fin F.card) mk'.toDist iP iR := by
                have h := d_eq_base hmk' hiA hiB hAB1 (iU := iP) (iV := iR)
                  (by rwa [hiP, hiR]) (by rwa [hiP, hiR])
                rwa [hiP, hiR] at h
              exact induced_fin3_of_triple hmk' hPQ hQR hPR hiP hiQ hiR hm_PQ hm_QR hm_PR
      obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
      exact ⟨m, hm⟩
  refine ⟨hiff, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hd1_AB : 0 < @dist X m₁.toDist A B := (@dist_pos X m₁).mpr hAB
  have hd2_AB : 0 < @dist X m₂.toDist A B := (@dist_pos X m₂).mpr hAB
  let k : ℝ := @dist X m₂.toDist A B / @dist X m₁.toDist A B
  have hk_pos : 0 < k := div_pos hd2_AB hd1_AB
  have hk_AB : @dist X m₂.toDist A B = k * @dist X m₁.toDist A B := by
    dsimp only [k]; rw [div_mul_cancel₀ _ hd1_AB.ne']
  have scale_of_notAll : ∀ {U V : X}, U ≠ V → ∀ {P Q : X},
      @dist X m₂.toDist U V = k * @dist X m₁.toDist U V →
      NotAllCollinear4 S U V P Q →
      @dist X m₂.toDist P Q = k * @dist X m₁.toDist P Q := by
    intro U V hUV P Q hUV_k hnot
    rw [propagatedDist_eq_dist_of_isEuclideanCompatible hm₂ hUV (Or.inr hnot),
      propagatedDist_eq_dist_of_isEuclideanCompatible hm₁ hUV (Or.inr hnot),
      hUV_k, propagatedDist_scale]
  have hk_AR₀ : @dist X m₂.toDist A R₀ = k * @dist X m₁.toDist A R₀ :=
    scale_of_notAll hAB hk_AB hnot_ABR_base
  refine ⟨k, hk_pos, fun P Q ↦ ?_⟩
  by_cases hPQ : P = Q
  · subst hPQ
    rw [@dist_self X m₂.toPseudoMetricSpace, @dist_self X m₁.toPseudoMetricSpace, mul_zero]
  by_cases hnot : NotAllCollinear4 S A B P Q
  · exact scale_of_notAll hAB hk_AB hnot
  · have hpair : onLine P ∧ onLine Q := by
      by_contra hn
      exact hnot ((notAllCollinear4_base_iff_not_onLine hAB hPQ).mpr hn)
    exact scale_of_notAll hAR₀ hk_AR₀ (hnot_onLine_pair hPQ hpair.1 hpair.2).2

end MainTheorem

/-! ### Trivial-Space Counterexamples (`manuscript.tex:276, 380`) -/

section TrivialSpaceCounterexamples

private def linOrderBetween {α : Type*} [LinearOrder α] (a b c : α) : Prop :=
  (a < b ∧ b < c) ∨ (c < b ∧ b < a)

private noncomputable def linOrderAngle {α : Type*} [LinearOrder α] (a b c : α) : ℝ :=
  @ite ℝ (linOrderBetween a b c) (Classical.propDecidable _) Real.pi 0

private lemma isPseudometricBetweenness_linOrderBetween (α : Type*) [LinearOrder α] :
    Metric.IsPseudometricBetweenness (linOrderBetween (α := α)) where
  ne_of_rel {a b c} h := by
    rcases h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · exact ⟨hab.ne, hbc.ne, (hab.trans hbc).ne⟩
    · exact ⟨hba.ne', hcb.ne', (hcb.trans hba).ne'⟩
  symm {_ _ _} h := h.symm
  not_swap_left {a b c} h h' := by
    rcases h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩ <;> rcases h' with ⟨hba', hac'⟩ | ⟨hca', hab'⟩
    · exact absurd hab (lt_asymm hba')
    · exact absurd (hab.trans hbc) (lt_asymm hca')
    · exact absurd (hcb.trans hba) (lt_asymm hac')
    · exact absurd hba (lt_asymm hab')
  menger {a b c d} habc hacd := by
    rcases habc with ⟨hab, hbc⟩ | ⟨hcb, hba⟩ <;> rcases hacd with ⟨hac, hcd⟩ | ⟨hdc, hca⟩
    · exact ⟨Or.inl ⟨hab, hbc.trans hcd⟩, Or.inl ⟨hbc, hcd⟩⟩
    · exact absurd (hab.trans hbc) (lt_asymm hca)
    · exact absurd (hcb.trans hba) (lt_asymm hac)
    · exact ⟨Or.inr ⟨hdc.trans hcb, hba⟩, Or.inr ⟨hdc, hcb⟩⟩

private lemma isAngleFunction_linOrderAngle (α : Type*) [LinearOrder α] :
    Metric.IsAngleFunction (linOrderBetween (α := α)) (linOrderAngle (α := α)) := by
  classical
  have hB_iff : ∀ a b c : α, a ≠ b → c ≠ b →
      (¬ linOrderBetween a b c ↔ a = c ∨ linOrderBetween b a c ∨ linOrderBetween b c a) := by
    intro a b c hab hcb
    constructor
    · intro hnot
      rcases lt_or_gt_of_ne hab with hab_lt | hba_lt <;>
        rcases lt_or_gt_of_ne hcb with hcb_lt | hbc_lt
      · rcases lt_trichotomy a c with hac | rfl | hca
        · exact Or.inr (Or.inr (Or.inr ⟨hac, hcb_lt⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨hca, hab_lt⟩))
      · exact False.elim (hnot (Or.inl ⟨hab_lt, hbc_lt⟩))
      · exact False.elim (hnot (Or.inr ⟨hcb_lt, hba_lt⟩))
      · rcases lt_trichotomy a c with hac | rfl | hca
        · exact Or.inr (Or.inl (Or.inl ⟨hba_lt, hac⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨hbc_lt, hca⟩))
    · rintro (rfl | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact lt_asymm h3 h4
      · exact lt_asymm h3 h4
      · exact lt_asymm h1 h3
      · exact lt_asymm (h2.trans h3) h4
      · exact lt_asymm (h1.trans h3) h4
      · exact lt_asymm h2 h4
      · exact lt_asymm (h1.trans h2) h3
      · exact lt_asymm h1 h3
      · exact lt_asymm h2 h4
      · exact lt_asymm (h1.trans h3) h4
  rw [Metric.isAngleFunction_iff]
  intro a b c hab hcb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [linOrderAngle]
    split_ifs
    · exact ⟨Real.pi_pos.le, le_rfl⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩
  · have hcomm : linOrderBetween a b c ↔ linOrderBetween c b a := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp only [linOrderAngle, hcomm]
  · constructor
    · intro h
      by_cases hbc : linOrderBetween a b c
      · simp [linOrderAngle, hbc, Real.pi_ne_zero] at h
      · exact (hB_iff a b c hab hcb).mp hbc
    · intro h
      have hnot := (hB_iff a b c hab hcb).mpr h
      simp [linOrderAngle, hnot]
  · constructor
    · intro h
      by_contra hnot
      simp [linOrderAngle, hnot, Real.pi_ne_zero.symm] at h
    · intro h
      simp [linOrderAngle, h]
  · intro d hbcd
    have hiff : linOrderBetween a b c ↔ linOrderBetween a b d := by
      rcases hbcd with ⟨hbc, hcd⟩ | ⟨hdc, hcb⟩
      · have hbd := hbc.trans hcd
        constructor <;> rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact Or.inl ⟨h1, hbd⟩
        · exact absurd hbc (lt_asymm h1)
        · exact Or.inl ⟨h1, hbc⟩
        · exact absurd hbd (lt_asymm h1)
      · have hdb := hdc.trans hcb
        constructor <;> rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact absurd hcb (lt_asymm h2)
        · exact Or.inr ⟨hdb, h2⟩
        · exact absurd hdb (lt_asymm h2)
        · exact Or.inr ⟨hcb, h2⟩
    simp only [linOrderAngle, hiff]

/-- Construct a canonical trivial angle space from any strict linear order `(α, <)` via
strict-order betweenness `(a < b ∧ b < c) ∨ (c < b ∧ b < a)` and `{0, π}`-valued angles. -/
noncomputable def angleSpaceOfLinearOrder (α : Type*) [LinearOrder α] : Metric.AngleSpace α :=
  @angleSpaceOfPseudometricBetweenness α (linOrderBetween (α := α))
    (isPseudometricBetweenness_linOrderBetween α) (linOrderAngle (α := α))
    (isAngleFunction_linOrderAngle α)

/-- Strict-order betweenness characterization for `angleSpaceOfLinearOrder α`. -/
@[simp]
theorem angleSpaceOfLinearOrder_between {α : Type*} [LinearOrder α] (a b c : α) :
    (angleSpaceOfLinearOrder α).between a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) :=
  Iff.rfl

/-- Every linear-order angle space is trivial. -/
theorem angleSpaceOfLinearOrder_isTrivial (α : Type*) [LinearOrder α] :
    (angleSpaceOfLinearOrder α).IsTrivial := by
  rw [AngleSpace.isTrivial_iff]
  intro a b c hab hbc hac
  simp only [angleSpaceOfLinearOrder_between]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
  · exact Or.inr (Or.inl (Or.inl ⟨h1, h2⟩))
  · rcases lt_or_gt_of_ne hac with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h2⟩))
    · exact Or.inl (Or.inr ⟨h3, h1⟩)
  · rcases lt_or_gt_of_ne hac with h3 | h3
    · exact Or.inl (Or.inl ⟨h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h3⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨h2, h1⟩))

/-- Every trivial angle space automatically satisfies conditions `(A)–(D)`. -/
theorem trivial_angleSpace_satisfies_AD {X : Type*} {S : Metric.AngleSpace X}
    (htriv : S.IsTrivial) :
    S.IsEuclidean ∧
    SatisfiesSecondAxiomOfCollinearity S ∧
    SatisfiesTetragonMetrizability S ∧
    SatisfiesGlobalCompatibility S := by
  have htriv' := (AngleSpace.isTrivial_def S).mp htriv
  refine ⟨AngleSpace.isEuclidean_iff.mpr fun a b c hab hbc hac ↦
      angle_sum_eq_pi_of_collinear S (htriv' a b c hab hbc hac),
    ?_, ?_, ?_⟩
  · rw [satisfiesSecondAxiomOfCollinearity_iff]
    intro a b c d hab _ _ hda hdb _ _ hnd _ _
    exact False.elim (hnd (htriv' a b d hab hdb.symm hda.symm))
  · rw [satisfiesTetragonMetrizability_iff]
    intro a b c d hab hac _ hbc _ _ hnd _ _ _
    exact False.elim (hnd (htriv' a b c hab hbc hac))
  · refine satisfiesGlobalCompatibilityII_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hinj, hnd⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hx
      exact False.elim (hnd 0 1 2 (by decide) (by decide) (by decide)
        (htriv' _ _ _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))))
    · obtain ⟨hinj, hnd⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hx
      exact False.elim (hnd 0 1 2 (by decide) (by decide) (by decide)
        (htriv' _ _ _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))))

/-- **Trivial-space non-uniqueness witness (`manuscript.tex:380`)**: the 4-point trivial angle
space from Section 2 satisfies compatibility while admitting Euclidean-compatible metrics that are
not scalar multiples of one another, showing why `S.IsNonTrivial` is required for uniqueness in
Theorem . -/
theorem trivial_fin4_satisfies_AD_nonunique :
    ∃ (S : Metric.AngleSpace (Fin 4)) (m₁ m₂ : MetricSpace (Fin 4)),
      Fintype.card (Fin 4) = 4 ∧
      S.IsTrivial ∧
      S.IsEuclidean ∧
      SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S ∧
      SatisfiesGlobalCompatibility S ∧
      S.IsEuclideanCompatibleMetric m₁ ∧
      S.IsEuclideanCompatibleMetric m₂ ∧
      ∀ c : ℝ, 0 < c → ∃ x y : Fin 4,
        @dist (Fin 4) m₂.toDist x y ≠ c * @dist (Fin 4) m₁.toDist x y := by
  obtain ⟨S, m₁, m₂, htriv, _, hm₁, hm₂, _, hnonprop⟩ :=
    trivialAngleSpace_exists_nonProportional_metrics
  obtain ⟨heuc, hsac, hmet, hg2⟩ := trivial_angleSpace_satisfies_AD htriv
  exact ⟨S, m₁, m₂, Fintype.card_fin 4, htriv, heuc, hsac, hmet, hg2, hm₁, hm₂, hnonprop⟩

/-- Trivial angle space on the lexicographically ordered plane `ℝ ×ₗ ℝ`. -/
noncomputable def lexRealAngleSpace : Metric.AngleSpace (ℝ ×ₗ ℝ) :=
  angleSpaceOfLinearOrder (ℝ ×ₗ ℝ)

/-- Betweenness characterization for `lexRealAngleSpace`. -/
@[simp]
theorem lexRealAngleSpace_between (a b c : ℝ ×ₗ ℝ) :
    lexRealAngleSpace.between a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) :=
  angleSpaceOfLinearOrder_between a b c

/-- `lexRealAngleSpace` is trivial and satisfies compatibility conditions `(A)–(D)` (with
uncountably many points, hence `≥ 4` points). -/
theorem lexRealAngleSpace_satisfies_AD :
    lexRealAngleSpace.IsTrivial ∧
    lexRealAngleSpace.IsEuclidean ∧
    SatisfiesSecondAxiomOfCollinearity lexRealAngleSpace ∧
    SatisfiesTetragonMetrizability lexRealAngleSpace ∧
    SatisfiesGlobalCompatibility lexRealAngleSpace := by
  have htriv : lexRealAngleSpace.IsTrivial := angleSpaceOfLinearOrder_isTrivial (ℝ ×ₗ ℝ)
  exact ⟨htriv, trivial_angleSpace_satisfies_AD htriv⟩

/-- **Counterexample to Section 3 remark on trivial angle spaces (`manuscript.tex:276`)**:
`lexRealAngleSpace` on `ℝ ×ₗ ℝ` is a trivial angle space (every triple of distinct points is
collinear), yet admits no Euclidean-compatible metric `m : MetricSpace (ℝ ×ₗ ℝ)`, refuting the
assertion at `manuscript.tex:276` that trivial angle spaces always admit infinitely many
Euclidean-compatible distance functions. -/
theorem not_exists_euclideanCompatible_metric_lexReal :
    ¬ ∃ m : MetricSpace (ℝ ×ₗ ℝ), lexRealAngleSpace.IsEuclideanCompatibleMetric m := by
  rintro ⟨m, hm⟩
  let o : ℝ ×ₗ ℝ := toLex (0, 0)
  let φ : ℝ ×ₗ ℝ → ℝ := fun x ↦
    if x < o then -@dist (ℝ ×ₗ ℝ) m.toDist x o else @dist (ℝ ×ₗ ℝ) m.toDist o x
  have hmono : StrictMono φ := by
    intro x y hxy
    have hd_xy : 0 < @dist (ℝ ×ₗ ℝ) m.toDist x y := (@dist_pos (ℝ ×ₗ ℝ) m).mpr hxy.ne
    rcases lt_trichotomy y o with hyo | rfl | hoy
    · have hxo : x < o := hxy.trans hyo
      have hbet : lexRealAngleSpace.between x y o := by
        simp only [lexRealAngleSpace, angleSpaceOfLinearOrder_between]
        exact Or.inl ⟨hxy, hyo⟩
      have hsb := (between_iff_strictBetween_of_isEuclideanCompatible hm x y o).mp hbet
      have hd_eq : @dist (ℝ ×ₗ ℝ) m.toDist x y + @dist (ℝ ×ₗ ℝ) m.toDist y o =
          @dist (ℝ ×ₗ ℝ) m.toDist x o := hsb.2.2.2
      dsimp only [φ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxo), ite_eq_left_of_eq_true _ _ (eq_true hyo)]
      linarith
    · have hd_xo : 0 < @dist (ℝ ×ₗ ℝ) m.toDist x o := (@dist_pos (ℝ ×ₗ ℝ) m).mpr hxy.ne
      dsimp only [φ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxy),
        ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl o)),
        @dist_self (ℝ ×ₗ ℝ) m.toPseudoMetricSpace]
      linarith
    · rcases lt_trichotomy x o with hxo | rfl | hox
      · have hd_xo : 0 < @dist (ℝ ×ₗ ℝ) m.toDist x o := (@dist_pos (ℝ ×ₗ ℝ) m).mpr hxo.ne
        have hd_oy : 0 < @dist (ℝ ×ₗ ℝ) m.toDist o y := (@dist_pos (ℝ ×ₗ ℝ) m).mpr hoy.ne
        dsimp only [φ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hxo),
          ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hoy))]
        linarith
      · have hd_oy : 0 < @dist (ℝ ×ₗ ℝ) m.toDist o y := (@dist_pos (ℝ ×ₗ ℝ) m).mpr hoy.ne
        dsimp only [φ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl o)),
          ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hoy)),
          @dist_self (ℝ ×ₗ ℝ) m.toPseudoMetricSpace]
        exact hd_oy
      · have hbet : lexRealAngleSpace.between o x y := by
          simp only [lexRealAngleSpace, angleSpaceOfLinearOrder_between]
          exact Or.inl ⟨hox, hxy⟩
        have hsb := (between_iff_strictBetween_of_isEuclideanCompatible hm o x y).mp hbet
        have hd_eq : @dist (ℝ ×ₗ ℝ) m.toDist o x + @dist (ℝ ×ₗ ℝ) m.toDist x y =
            @dist (ℝ ×ₗ ℝ) m.toDist o y := hsb.2.2.2
        dsimp only [φ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hox)),
          ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hoy))]
        linarith
  have ex_rat : ∀ r : ℝ, ∃ q : ℚ,
      φ (toLex (r, 0)) < (q : ℝ) ∧ (q : ℝ) < φ (toLex (r, 1)) := by
    intro r
    have hlt : toLex (r, (0 : ℝ)) < toLex (r, (1 : ℝ)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
    exact exists_rat_btwn (hmono hlt)
  let q : ℝ → ℚ := fun r ↦ Classical.choose (ex_rat r)
  have hq_mono : StrictMono q := by
    intro r₁ r₂ hr
    have h1 := (Classical.choose_spec (ex_rat r₁)).2
    have h2 := (Classical.choose_spec (ex_rat r₂)).1
    have hlt : toLex (r₁, (1 : ℝ)) < toLex (r₂, (0 : ℝ)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
    have hφ : φ (toLex (r₁, (1 : ℝ))) < φ (toLex (r₂, (0 : ℝ))) := hmono hlt
    exact Rat.cast_lt.mp (h1.trans (hφ.trans h2))
  exact not_countable (hq_mono.injective.countable)

end TrivialSpaceCounterexamples

end Papers.arxiv_2011_12152

end
