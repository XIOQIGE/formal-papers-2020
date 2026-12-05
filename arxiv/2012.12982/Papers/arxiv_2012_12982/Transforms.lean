module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Belardinelli, Rasmus K. Rendsvig,
   "Awareness Logic: A Kripke-based Rendition of the Heifetz-Meier-Schipper Model",
   arXiv:2012.12982 (v1), https://arxiv.org/abs/2012.12982v1, DOI:
   https://doi.org/10.1007/978-3-030-65840-3_3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Unawareness
public import Papers.arxiv_2012_12982.KripkeLattice
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Model Transformations Between HMS Structures and Kripke Lattices

Formalization of Figure 1 and Section 4 of Gaia Belardinelli and Rasmus K. Rendsvig, *Awareness
Logic: A Kripke-based Rendition of the Heifetz-Meier-Schipper Model* (`arXiv:2012.12982v1`),
together with an alternating unravelling construction to equivalence Kripke lattices, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_12982.lTransformRel`, `Papers.arxiv_2012_12982.lTransformVal`,
  `Papers.arxiv_2012_12982.lTransformBase`, `Papers.arxiv_2012_12982.lTransformAwareMap`,
  `Papers.arxiv_2012_12982.lTransform`, `Papers.arxiv_2012_12982.stateCorr`: the $L$-transform
  sending any HMS unawareness structure to a Kripke lattice over $\top$, with state correspondence
  $\ell$.
- `Papers.arxiv_2012_12982.lTransformAwareMap_eq_of_exists_definedAtoms`,
  `Papers.arxiv_2012_12982.exists_hms_empty_exact_definedAtoms`: agreement with the
  minimum-space awareness formula when $X = At(S)$ is realized, and counterexample when empty.
- `Papers.arxiv_2012_12982.mem_latticeInfoCell_lTransform_iff`,
  `Papers.arxiv_2012_12982.lTransform_isAwarenessMap`,
  `Papers.arxiv_2012_12982.lTransformBase_hasReflRel`,
  `Papers.arxiv_2012_12982.lTransformRel_trans`,
  `Papers.arxiv_2012_12982.lTransform_hasEquivRel_iff`,
  `Papers.arxiv_2012_12982.exists_hms_lTransform_not_symm`: cell characterization, awareness-map
  verification, reflexivity and transitivity, symmetry criterion, and asymmetry counterexample.
- `Papers.arxiv_2012_12982.UnravelWorld`, `Papers.arxiv_2012_12982.unravelBase`,
  `Papers.arxiv_2012_12982.unravelKLM`, `Papers.arxiv_2012_12982.unravelKLM_hasEquivRel`:
  alternating path unravelling to equivalence Kripke lattices.
- `Papers.arxiv_2012_12982.hTransformPoss`, `Papers.arxiv_2012_12982.hTransformValCarrier`,
  `Papers.arxiv_2012_12982.hTransform`: the $H$-transform from equivalence Kripke lattices to
  HMS unawareness structures.
- `Papers.arxiv_2012_12982.FirmHMSWorld`, `Papers.arxiv_2012_12982.buyerOwnerHMS`,
  `Papers.arxiv_2012_12982.buyerOwnerHMSWorld`,
  `Papers.arxiv_2012_12982.buyerOwnerHMS_lTransform_hasEquivRel`,
  `Papers.arxiv_2012_12982.stateCorr_buyerOwnerHMS_neg_i_pair`,
  `Papers.arxiv_2012_12982.buyerOwnerHMS_epistemic_profile`,
  `Papers.arxiv_2012_12982.no_buyer_hms_fig1_lawsuit_space`: Buyer-Owner HMS structure,
  multi-valued state correspondence witness, epistemic profile, and $\ell$-space obstruction.

## Source correspondence

- , , ,
   (`main.tex`, lines 269-529): `FirmHMSWorld`, `buyerOwnerHMS`,
  `buyerOwnerHMSWorld`, `buyerOwnerHMS_lTransform_hasEquivRel`,
  `stateCorr_buyerOwnerHMS_neg_i_pair`, `buyerOwnerHMS_epistemic_profile`,
  `no_buyer_hms_fig1_lawsuit_space`.
- , ,  (`main.tex`,
  lines 799-890): `lTransformRel`, `lTransformVal`, `lTransformBase`, `lTransformAwareMap`,
  `lTransformAwareMap_eq_of_exists_definedAtoms`, `stateCorr`, `stateCorr_nonempty`.
-  (`main.tex`, lines 900-911): `mem_latticeInfoCell_lTransform_iff`.
-  (`main.tex`, lines 913-964): `lTransform_isAwarenessMap`,
  `lTransform`.
-  (`main.tex`, lines 966-1006): `lTransformBase_hasReflRel`,
  `lTransformRel_trans`, `lTransform_hasEquivRel_iff`, `lTransform_hasEquivRel_iff_symm`.
- ,  (`main.tex`, lines 1009-1102):
  `hTransformSpaces`, `hTransformPoss`, `hTransformValCarrier`, `hTransform`.

## Formalization Notes

1. In  (`main.tex`, lines 842-845) and
   (`main.tex`, lines 925, 953), $S_X = \min\{S \in \mathcal{S} \colon At(S) = X\}$ assumes every
   $X \subseteq At$ equals $At(S)$ for some $S \in \mathcal{S}$
   (`exists_hms_empty_exact_definedAtoms`); `M.minSpace X` with intersection by $X$ satisfies
   **D**, **II**, and **NS** unconditionally and agrees whenever $X = At(S)$ is realized
   (`lTransformAwareMap_eq_of_exists_definedAtoms`).
2. In  (`main.tex`, lines 994-1006), line 1004 infers
   $r^T_{S'}(w) \in \Pi_a(v)$ from $r^T_S(w) \in r^{S'}_S(\Pi_a(v))$, failing when $S \prec S'$
   (`exists_hms_lTransform_not_symm`); symmetry holds iff $S(\Pi_a(w)) = S(\Pi_a(v))$ along $R_a$
   (`lTransform_hasEquivRel_iff`), and `unravelKLM` provides an unconditional equivalence Kripke
   lattice construction.
3. In  (`main.tex`, lines 360-507), merging $(i, \ell)$ and $(\neg i, \ell)$
   onto $\ell \in S_{\{\ell\}}$ conflicts with Buyer's awareness of $\ell$
   (`no_buyer_hms_fig1_lawsuit_space`); following ,
   `buyerOwnerHMS` omits $S_{\{\ell\}}$ and assigns Owner full spaces on projections.
-/

public section

namespace Papers.arxiv_2012_12982

open MultiModal Unawareness

universe u v w

/-! ### Subsection 4.1: From HMS Structures to Kripke Lattice Structures -/

section LTransform

variable {Ag : Type u} {At : Type v}

/-- Accessibility relation $R_a$ on the maximal state space $\top$ of an HMS structure `M`:
$(w, v) \in R_a$ iff the projection of $v$ to $S(\Pi_a(w))$ belongs to $\Pi_a(w)$. -/
noncomputable def lTransformRel (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    SetRel (⊤ : M.Space) (⊤ : M.Space) :=
  { q | (M.proj (le_top : M.possSpace a (q.1 : M.World) ≤ ⊤) q.2 : M.World) ∈
      M.poss a (q.1 : M.World) }
theorem lTransformRel_def (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    lTransformRel M a =
      { q | (M.proj (le_top : M.possSpace a (q.1 : M.World) ≤ ⊤) q.2 : M.World) ∈
          M.poss a (q.1 : M.World) } := by rfl
@[simp, grind =] theorem mem_lTransformRel_iff {M : Unawareness.Structure.{u, v, w} Ag At}
    {a : Ag} {w v : (⊤ : M.Space)} :
    (w, v) ∈ lTransformRel M a ↔
      (M.proj (le_top : M.possSpace a (w : M.World) ≤ ⊤) v : M.World) ∈
        M.poss a (w : M.World) := by rfl

/-- When $\Pi_a(w) \subseteq S$, $(w, v) \in R_a$ is tested by projecting $v$ to $S$. -/
theorem mem_lTransformRel_iff_of_poss_subset {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {S : M.Space} {w v : (⊤ : M.Space)} (hS : M.poss a (w : M.World) ⊆ (S : Set M.World)) :
    (w, v) ∈ lTransformRel M a ↔
      (M.proj (le_top : S ≤ ⊤) v : M.World) ∈ M.poss a (w : M.World) := by
  have hEq : M.possSpace a (w : M.World) = S := M.possSpace_eq_iff.mpr hS
  rw [mem_lTransformRel_iff]; subst hEq; rfl

private lemma proj_eq_of_eq {F : Unawareness.Frame.{u, w} Ag} {S S₁ S₂ : F.Space} (hS : S₁ = S₂)
    (h₁ : S ≤ S₁) (h₂ : S ≤ S₂) {x₁ : S₁} {x₂ : S₂} (hx : (x₁ : F.World) = (x₂ : F.World)) :
    F.proj h₁ x₁ = F.proj h₂ x₂ := by subst hS; cases Subtype.ext hx; rfl

private lemma proj_eq_of_base_eq {F : Unawareness.Frame.{u, w} Ag} {S₁ S₂ S' : F.Space}
    (hS : S₁ = S₂) (h₁ : S₁ ≤ S') (h₂ : S₂ ≤ S') (x : S') :
    (F.proj h₁ x : F.World) = (F.proj h₂ x : F.World) := by subst hS; rfl

/-- Characterization of $(w, v) \in R_a$ via upward closure: $(w, v) \in R_a$ iff
$v \in \Pi_a(w)^\uparrow$. -/
theorem mem_lTransformRel_iff_mem_upClosure {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {w v : (⊤ : M.Space)} :
    (w, v) ∈ lTransformRel M a ↔ (v : M.World) ∈ M.upClosure (M.poss a (w : M.World)) := by
  rw [M.mem_upClosure_of_subset (M.poss_subset_possSpace a (w : M.World)), mem_lTransformRel_iff]
  have hv : M.spaceOf (v : M.World) = ⊤ := M.spaceOf_coe v
  refine ⟨fun h ↦ ⟨hv.symm ▸ le_top, ?_⟩, fun ⟨hle, h⟩ ↦ ?_⟩
  · have hEq := proj_eq_of_eq hv (hv.symm ▸ le_top) (le_top : M.possSpace a (w : M.World) ≤ ⊤)
      (x₁ := ⟨(v : M.World), M.mem_spaceOf (v : M.World)⟩) (x₂ := v) rfl
    exact congrArg Subtype.val hEq ▸ h
  · have hEq := proj_eq_of_eq hv hle (le_top : M.possSpace a (w : M.World) ≤ ⊤)
      (x₁ := ⟨(v : M.World), M.mem_spaceOf (v : M.World)⟩) (x₂ := v) rfl
    exact congrArg Subtype.val hEq.symm ▸ h

/-- Atomic valuation $V(p) = \{w \in \top \mid w \in V_M(p)\}$ of the $L$-transform. -/
def lTransformVal (M : Unawareness.Structure.{u, v, w} Ag At) (p : At) : Set (⊤ : M.Space) :=
  { w : (⊤ : M.Space) | (w : M.World) ∈ M.val p }
theorem lTransformVal_def (M : Unawareness.Structure.{u, v, w} Ag At) (p : At) :
    lTransformVal M p = { w : (⊤ : M.Space) | (w : M.World) ∈ M.val p } := by rfl
@[simp, grind =] theorem mem_lTransformVal_iff {M : Unawareness.Structure.{u, v, w} Ag At}
    {p : At} {w : (⊤ : M.Space)} : w ∈ lTransformVal M p ↔ (w : M.World) ∈ M.val p := by rfl

/-- Underlying full-vocabulary Kripke structure $\mathtt{K} = (\top, R, V)$ of $L(\mathsf{M})$. -/
noncomputable abbrev lTransformBase (M : Unawareness.Structure.{u, v, w} Ag At) :
    FullKripke.{u, v, w} Ag At where
  World := (⊤ : M.Space)
  nonempty := (M.spaces_nonempty ⊤).to_subtype
  rel := lTransformRel M
  val p := lTransformVal M p.1
theorem lTransformBase_world (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransformBase M).World = (⊤ : M.Space) := by rfl
theorem lTransformBase_rel (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransformBase M).rel = lTransformRel M := by rfl
@[simp, grind =] theorem lTransformBase_valAt (M : Unawareness.Structure.{u, v, w} Ag At)
    (p : At) : (lTransformBase M).valAt p = lTransformVal M p := by rw [FullKripke.valAt_def]

/-- Awareness map $\pi_a$ of $L(\mathsf{M})$, mapping $w_X = (w, X)$ to $(w, X \cap At(S_Y))$
where $S_Y = S(\Pi_a(r^\top_{S_X}(w)))$ and $S_X = \bigsqcup_{p \in X} S(V_M(p))$. -/
noncomputable def lTransformAwareMap (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld (lTransformBase M)) : LatticeWorld (lTransformBase M) :=
  (u.1, u.2 ∩ M.definedAtoms
    (M.possSpace a (M.proj (le_top : M.minSpace u.2 ≤ ⊤) u.1) : Set M.World))
theorem lTransformAwareMap_def (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld (lTransformBase M)) :
    lTransformAwareMap M a u =
      (u.1, u.2 ∩ M.definedAtoms
        (M.possSpace a (M.proj (le_top : M.minSpace u.2 ≤ ⊤) u.1) : Set M.World)) := by rfl
@[simp, grind =] theorem lTransformAwareMap_fst (M : Unawareness.Structure.{u, v, w} Ag At)
    (a : Ag) (u : LatticeWorld (lTransformBase M)) : (lTransformAwareMap M a u).1 = u.1 := by rfl

/-- By `possSpace_proj`, the awareness vocabulary of `lTransformAwareMap M a` at `(w, X)`
simplifies to $X \cap At(S(\Pi_a(w)))$. -/
@[simp, grind =] theorem lTransformAwareMap_snd_eq (M : Unawareness.Structure.{u, v, w} Ag At)
    (a : Ag) (w : (⊤ : M.Space)) (X : Set At) :
    (lTransformAwareMap M a (w, X)).2 =
      X ∩ M.definedAtoms (M.possSpace a (w : M.World) : Set M.World) := by
  rw [lTransformAwareMap_def]; dsimp only
  rw [M.possSpace_proj a (le_top : M.minSpace X ≤ ⊤) w, M.definedAtoms_inf]
  have hsub := M.subset_definedAtoms_minSpace X
  ext p; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨hpX, hpP, _⟩ ↦ ⟨hpX, hpP⟩, fun ⟨hpX, hpP⟩ ↦ ⟨hpX, hpP, hsub hpX⟩⟩

/-- Simplified evaluation of `lTransformAwareMap M a (w, X)`. -/
theorem lTransformAwareMap_apply_eq (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (w : (⊤ : M.Space)) (X : Set At) :
    lTransformAwareMap M a (w, X) =
      (w, X ∩ M.definedAtoms (M.possSpace a (w : M.World) : Set M.World)) :=
  Prod.ext rfl (lTransformAwareMap_snd_eq M a w X)

/-- Whenever $X$ is realized as $At(S)$ for some state space $S \in \mathcal{S}$, `M.minSpace X`
is the least element of $\{S \in \mathcal{S} \mid At(S) = X\}$ and `lTransformAwareMap` agrees
identically with $(w, At(S(\Pi_a(r^\top_{S_X}(w)))))$. -/
theorem lTransformAwareMap_eq_of_exists_definedAtoms (M : Unawareness.Structure.{u, v, w} Ag At)
    (a : Ag) (w : (⊤ : M.Space)) {X : Set At}
    (hX : ∃ S : M.Space, M.definedAtoms (S : Set M.World) = X) :
    IsLeast { S : M.Space | M.definedAtoms (S : Set M.World) = X } (M.minSpace X) ∧
      X ∩ M.definedAtoms
        (M.possSpace a (M.proj (le_top : M.minSpace X ≤ ⊤) w) : Set M.World) =
          M.definedAtoms (M.possSpace a (M.proj (le_top : M.minSpace X ≤ ⊤) w) : Set M.World) ∧
      lTransformAwareMap M a (w, X) =
        (w, M.definedAtoms
          (M.possSpace a (M.proj (le_top : M.minSpace X ≤ ⊤) w) : Set M.World)) := by
  have hmin_eq := M.definedAtoms_minSpace_of_exists hX
  have hleast : IsLeast { S : M.Space | M.definedAtoms (S : Set M.World) = X } (M.minSpace X) :=
    ⟨hmin_eq, fun _ hS ↦ M.minSpace_le_iff.mpr (by rw [hS])⟩
  let wX := M.proj (le_top : M.minSpace X ≤ ⊤) w
  have hle := (M.possSpace_le_spaceOf a (wX : M.World)).trans_eq (M.spaceOf_coe wX)
  have hinter := Set.inter_eq_right.mpr ((M.definedAtoms_mono_space hle).trans hmin_eq.subset)
  exact ⟨hleast, hinter, (lTransformAwareMap_def M a (w, X)).trans (Prod.ext rfl hinter)⟩

/-- State correspondence $\ell : \Omega_{\mathsf{M}} \to \mathcal{P}(\Omega_{L(\mathsf{M})})$
sending each state $s \in \Omega_{\mathsf{M}}$ to all top worlds projecting to $s$, tagged with
the defined-atom vocabulary $At(S(s))$. -/
noncomputable def stateCorr (M : Unawareness.Structure.{u, v, w} Ag At) (s : M.World) :
    Set (LatticeWorld (lTransformBase M)) :=
  { u | u.2 = M.definedAtoms (M.spaceOf s : Set M.World) ∧
      (M.proj (le_top : M.spaceOf s ≤ ⊤) u.1 : M.World) = s }
theorem stateCorr_def (M : Unawareness.Structure.{u, v, w} Ag At) (s : M.World) :
    stateCorr M s =
      { u | u.2 = M.definedAtoms (M.spaceOf s : Set M.World) ∧
          (M.proj (le_top : M.spaceOf s ≤ ⊤) u.1 : M.World) = s } := by rfl
@[simp, grind =] theorem mem_stateCorr_iff {M : Unawareness.Structure.{u, v, w} Ag At}
    {s : M.World} {u : LatticeWorld (lTransformBase M)} :
    u ∈ stateCorr M s ↔
      u.2 = M.definedAtoms (M.spaceOf s : Set M.World) ∧
        (M.proj (le_top : M.spaceOf s ≤ ⊤) u.1 : M.World) = s := by rfl

/-- Every image $\ell(s)$ is contained in $W_{At(S(s))}$. -/
theorem stateCorr_subset_restrictedWorldSet (M : Unawareness.Structure.{u, v, w} Ag At)
    (s : M.World) :
    stateCorr M s ⊆
      restrictedWorldSet (lTransformBase M) (M.definedAtoms (M.spaceOf s : Set M.World)) :=
  fun _ hu ↦ mem_restrictedWorldSet_iff.mpr hu.1

/-- Every state $s \in \Omega_{\mathsf{M}}$ has a nonempty correspondence set $\ell(s)$. -/
theorem stateCorr_nonempty (M : Unawareness.Structure.{u, v, w} Ag At) (s : M.World) :
    (stateCorr M s).Nonempty := by
  obtain ⟨w, hw⟩ := M.proj_surjective (le_top : M.spaceOf s ≤ ⊤) ⟨s, M.mem_spaceOf s⟩
  exact ⟨(w, M.definedAtoms (M.spaceOf s : Set M.World)), rfl, congrArg Subtype.val hw⟩

/-- Every top-space world $w \in \top$ corresponds to `(w, Set.univ)` in $\ell(w)$. -/
theorem mem_stateCorr_top (M : Unawareness.Structure.{u, v, w} Ag At) (w : (⊤ : M.Space)) :
    (w, Set.univ) ∈ stateCorr M (w : M.World) := by
  rw [mem_stateCorr_iff]; have hsp : M.spaceOf (w : M.World) = ⊤ := M.spaceOf_coe w
  refine ⟨by simp [hsp], ?_⟩
  have hEq := proj_eq_of_eq hsp.symm (le_top : M.spaceOf (w : M.World) ≤ ⊤)
    (le_refl (M.spaceOf (w : M.World))) (x₁ := w)
    (x₂ := ⟨(w : M.World), M.mem_spaceOf (w : M.World)⟩) rfl
  rw [congrArg Subtype.val hEq, M.proj_refl]; rfl

/-- If $\Pi_a(w) \subseteq S$, then $v_Y \in I_a(w_Y)$ in $L(\mathsf{M})$ iff the projection of
$v$ to $S$ belongs to $\Pi_a(w)$. -/
theorem mem_latticeInfoCell_lTransform_iff (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (w v : (⊤ : M.Space)) (Y : Set At) {S : M.Space}
    (hS : M.poss a (w : M.World) ⊆ (S : Set M.World)) :
    (v, Y) ∈ latticeInfoCell (lTransformBase M) a (w, Y) ↔
      (M.proj (le_top : S ≤ ⊤) v : M.World) ∈ M.poss a (w : M.World) := by
  rw [mem_latticeInfoCell_iff, mem_lTransformRel_iff_of_poss_subset hS]; simp

/-- Along $R_a$, possibility spaces are monotone: $(w, v) \in R_a$ implies
$S(\Pi_a(w)) \le S(\Pi_a(v))$. -/
theorem possSpace_le_of_mem_lTransformRel {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {w v : (⊤ : M.Space)} (hwv : (w, v) ∈ lTransformRel M a) :
    M.possSpace a (w : M.World) ≤ M.possSpace a (v : M.World) := by
  have hstat := M.possSpace_eq_of_mem_poss (mem_lTransformRel_iff.mp hwv)
  rw [M.possSpace_proj a (le_top : M.possSpace a (w : M.World) ≤ ⊤) v] at hstat
  exact inf_eq_right.mp hstat

/-- For every HMS structure `M` and agent `a`, `lTransformAwareMap M a` satisfies Downwards
(**D**), Introspective Idempotence (**II**), and No Surprises (**NS**). -/
theorem lTransform_isAwarenessMap (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    IsAwarenessMap (lTransformBase M) a (lTransformAwareMap M a) := by
  let A : (lTransformBase M).World → Set At :=
    fun z ↦ M.definedAtoms (M.possSpace a (z : M.World) : Set M.World)
  rw [show lTransformAwareMap M a = fun u ↦ (u.1, u.2 ∩ A u.1) from
    funext fun ⟨w, X⟩ ↦ lTransformAwareMap_apply_eq M a w X]
  exact (isAwarenessMap_inter_iff (lTransformBase M) a A).mpr fun _ _ hwv ↦
    M.definedAtoms_mono_space (possSpace_le_of_mem_lTransformRel hwv)

/-- The $L$-transform Kripke lattice structure $L(\mathsf{M})$ associated to an HMS unawareness
structure `M`. -/
noncomputable abbrev lTransform (M : Unawareness.Structure.{u, v, w} Ag At) :
    KripkeLattice.{u, v, w} Ag At :=
  ⟨lTransformBase M, lTransformAwareMap M, lTransform_isAwarenessMap M⟩
theorem lTransform_def (M : Unawareness.Structure.{u, v, w} Ag At) :
    lTransform M = ⟨lTransformBase M, lTransformAwareMap M, lTransform_isAwarenessMap M⟩ := by rfl
theorem lTransform_base (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).base = lTransformBase M := by rfl
theorem lTransform_awareMap (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).awareMap = lTransformAwareMap M := by rfl

/-- Generalized reflexivity implies that $R_a$ in $L(\mathsf{M})$ is unconditionally reflexive. -/
theorem lTransformRel_refl (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (w : (⊤ : M.Space)) : (w, w) ∈ lTransformRel M a := by
  rw [mem_lTransformRel_iff_mem_upClosure, M.upClosure_def]; exact M.gen_refl a (w : M.World)

/-- Every $L$-transform base Kripke structure has reflexive accessibility relations. -/
theorem lTransformBase_hasReflRel (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransformBase M).HasReflRel := KripkeFor.hasReflRel_iff.mpr (lTransformRel_refl M)

/-- Every $L$-transform Kripke lattice structure has reflexive accessibility relations. -/
theorem lTransform_hasReflRel (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).HasReflRel := KripkeLattice.hasReflRel_iff.mpr (lTransformBase_hasReflRel M)

/-- Stationarity and Projections Preserve Ignorance imply that $R_a$ in $L(\mathsf{M})$ is
unconditionally transitive. -/
theorem lTransformRel_trans {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {w v u : (⊤ : M.Space)} (hwv : (w, v) ∈ lTransformRel M a)
    (hvu : (v, u) ∈ lTransformRel M a) : (w, u) ∈ lTransformRel M a := by
  rw [mem_lTransformRel_iff] at hwv
  rw [mem_lTransformRel_iff_mem_upClosure, M.upClosure_def] at hvu ⊢
  have hppi := M.proj_preserve_ignorance a (le_top : M.possSpace a (w : M.World) ≤ ⊤) v hvu
  rwa [M.stationarity a hwv] at hppi

/-- `(lTransform M)` has equivalence accessibility relations iff $S(\Pi_a(w)) = S(\Pi_a(v))$
whenever $(w, v) \in R_a$. -/
theorem lTransform_hasEquivRel_iff (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).HasEquivRel ↔
      ∀ (a : Ag) (w v : (⊤ : M.Space)),
        (w, v) ∈ lTransformRel M a →
          M.possSpace a (w : M.World) = M.possSpace a (v : M.World) := by
  rw [KripkeLattice.hasEquivRel_iff, KripkeFor.hasEquivRel_iff]
  refine ⟨fun hEq a w v hwv ↦ le_antisymm (possSpace_le_of_mem_lTransformRel hwv)
    (possSpace_le_of_mem_lTransformRel ((hEq a).symm hwv)), fun hinv a ↦ ?_⟩
  refine ⟨lTransformRel_refl M a, fun {w v} hwv ↦ ?_, fun hwv hvu ↦ lTransformRel_trans hwv hvu⟩
  have hSS' := hinv a w v hwv
  rw [lTransformBase_rel, mem_lTransformRel_iff] at hwv ⊢
  let S : M.Space := M.possSpace a (v : M.World)
  have hwvS : (M.proj (le_top : S ≤ ⊤) v : M.World) ∈ M.poss a (w : M.World) :=
    proj_eq_of_base_eq hSS' (le_top : M.possSpace a (w : M.World) ≤ ⊤) (le_top : S ≤ ⊤) v ▸ hwv
  have hppk := M.proj_preserve_knowledge a (le_refl S) (le_top : S ≤ ⊤) v
    (M.poss_subset_possSpace a (v : M.World))
  have hposs_eq : M.poss a (v : M.World) = M.poss a (w : M.World) := by
    rw [← M.stationarity a hwvS, ← hppk, M.proj_refl S, Set.image_id]
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun hz ↦ ⟨z, M.poss_subset_possSpace a (v : M.World) hz, hz, rfl⟩,
      fun ⟨_, _, hz, rfl⟩ ↦ hz⟩
  rw [hposs_eq]
  exact proj_eq_of_base_eq hSS' (le_top : M.possSpace a (w : M.World) ≤ ⊤) (le_top : S ≤ ⊤) w ▸
    mem_lTransformRel_iff.mp (lTransformRel_refl M a w)

/-- Symmetry characterization of `(lTransform M).HasEquivRel`. -/
theorem lTransform_hasEquivRel_iff_symm (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).HasEquivRel ↔
      ∀ (a : Ag) (w v : (⊤ : M.Space)),
        (w, v) ∈ lTransformRel M a → (v, w) ∈ lTransformRel M a := by
  rw [KripkeLattice.hasEquivRel_iff, KripkeFor.hasEquivRel_iff]
  exact ⟨fun h a _ _ hwv ↦ (h a).symm hwv,
    fun hsymm a ↦ ⟨lTransformRel_refl M a, fun {w v} hwv ↦ hsymm a w v hwv,
      fun hwv hvu ↦ lTransformRel_trans hwv hvu⟩⟩

end LTransform

/-! ### Finite-Chain HMS Counterexamples and Buyer-Owner Structure -/

section FiniteChainHMS

private def chainSpaceSet {W : Type} {n : ℕ} (level : W → Fin (n + 1)) (k : Fin (n + 1)) :
    Set W := { w | level w = k }
private def chainSpaces {W : Type} {n : ℕ} (level : W → Fin (n + 1)) : Set (Set W) :=
  Set.range (chainSpaceSet level)
private def mkChainSpace {W : Type} {n : ℕ} (level : W → Fin (n + 1)) (k : Fin (n + 1)) :
    SpaceElem (chainSpaces level) := ⟨chainSpaceSet level k, ⟨k, rfl⟩⟩
private noncomputable def chainIdx {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    (S : SpaceElem (chainSpaces level)) : Fin (n + 1) := Classical.choose S.2

private lemma mkChainSpace_chainIdx {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    (S : SpaceElem (chainSpaces level)) : mkChainSpace level (chainIdx S) = S :=
  SpaceElem.ext (Classical.choose_spec S.2)

private lemma chainIdx_mkChainSpace {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    {rep : Fin (n + 1) → W} (hrep : ∀ k, level (rep k) = k) (k : Fin (n + 1)) :
    chainIdx (mkChainSpace level k) = k := by
  have hmem : rep k ∈ (mkChainSpace level (chainIdx (mkChainSpace level k)) : Set W) := by
    rw [mkChainSpace_chainIdx]; exact hrep k
  exact hmem.symm.trans (hrep k)

private lemma mem_chainSpace_iff {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    {S : SpaceElem (chainSpaces level)} {w : W} : w ∈ (S : Set W) ↔ level w = chainIdx S := by
  conv_lhs => rw [← mkChainSpace_chainIdx S]
  rfl

private noncomputable def chainEquiv {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    {rep : Fin (n + 1) → W} (hrep : ∀ k, level (rep k) = k) :
    SpaceElem (chainSpaces level) ≃ Fin (n + 1) :=
  ⟨chainIdx, mkChainSpace level, mkChainSpace_chainIdx, chainIdx_mkChainSpace hrep⟩

@[instance_reducible]
private noncomputable def chainCompleteLattice {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    {rep : Fin (n + 1) → W} (hrep : ∀ k, level (rep k) = k) :
    CompleteLattice (SpaceElem (chainSpaces level)) :=
  let hinj : Function.Injective (@chainIdx W n level) := fun S₁ S₂ h ↦ by
    rw [← mkChainSpace_chainIdx S₁, ← mkChainSpace_chainIdx S₂, h]
  let lat : Lattice (SpaceElem (chainSpaces level)) :=
    { PartialOrder.lift chainIdx hinj with
      sup S₁ S₂ := mkChainSpace level (chainIdx S₁ ⊔ chainIdx S₂)
      le_sup_left _ _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact le_sup_left
      le_sup_right _ _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact le_sup_right
      sup_le _ _ _ h₁ h₂ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact sup_le h₁ h₂
      inf S₁ S₂ := mkChainSpace level (chainIdx S₁ ⊓ chainIdx S₂)
      inf_le_left _ _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact inf_le_left
      inf_le_right _ _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact inf_le_right
      le_inf _ _ _ h₁ h₂ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact le_inf h₁ h₂ }
  let bd : @BoundedOrder (SpaceElem (chainSpaces level)) lat.toLE :=
    { top := mkChainSpace level (Fin.last n)
      le_top _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact Fin.le_last _
      bot := mkChainSpace level 0
      bot_le _ := by
        change chainIdx _ ≤ chainIdx _; rw [chainIdx_mkChainSpace hrep]; exact Fin.zero_le _ }
  @Fintype.toCompleteLattice (SpaceElem (chainSpaces level))
    (Fintype.ofEquiv (Fin (n + 1)) (chainEquiv hrep).symm) lat bd

private noncomputable def chainProj {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    (projRaw : Fin (n + 1) → W → W) (hproj_level : ∀ k w, k ≤ level w → level (projRaw k w) = k)
    {S S' : SpaceElem (chainSpaces level)} (h : chainIdx S ≤ chainIdx S') (x : S') : S :=
  ⟨projRaw (chainIdx S) x.1,
    mem_chainSpace_iff.mpr (hproj_level (chainIdx S) x.1 ((mem_chainSpace_iff.mp x.2).symm ▸ h))⟩

private lemma chainProj_surjective {W : Type} {n : ℕ} {level : W → Fin (n + 1)}
    (projRaw : Fin (n + 1) → W → W) (hproj_level : ∀ k w, k ≤ level w → level (projRaw k w) = k)
    (hproj_surj : ∀ k₁ k₂ y, k₁ ≤ k₂ → level y = k₁ → ∃ x, level x = k₂ ∧ projRaw k₁ x = y)
    {S S' : SpaceElem (chainSpaces level)} (h : chainIdx S ≤ chainIdx S') :
    Function.Surjective (chainProj projRaw hproj_level h) := fun ⟨y, hy⟩ ↦
  let ⟨x, hx_lvl, hx_proj⟩ := hproj_surj (chainIdx S) (chainIdx S') y h (mem_chainSpace_iff.mp hy)
  ⟨⟨x, mem_chainSpace_iff.mpr hx_lvl⟩, Subtype.ext hx_proj⟩

private noncomputable abbrev mkChainFrame {Ag W : Type} {n : ℕ}
    (level : W → Fin (n + 1)) (rep : Fin (n + 1) → W) (projRaw : Fin (n + 1) → W → W)
    (possRel : Ag → W → W → Bool) (possLevel : Ag → W → Fin (n + 1))
    (hrep : ∀ k, level (rep k) = k)
    (hproj_level : ∀ k w, k ≤ level w → level (projRaw k w) = k)
    (hproj_surj : ∀ k₁ k₂ y, k₁ ≤ k₂ → level y = k₁ → ∃ x, level x = k₂ ∧ projRaw k₁ x = y)
    (hproj_refl : ∀ w, projRaw (level w) w = w)
    (hproj_comp : ∀ k₁ k₂ w, k₁ ≤ k₂ → k₂ ≤ level w → projRaw k₁ (projRaw k₂ w) = projRaw k₁ w)
    (hconf_le : ∀ a w, possLevel a w ≤ level w)
    (hconf_mem : ∀ a w x, possRel a w x = true → level x = possLevel a w)
    (hgen_refl : ∀ a w, possRel a w (projRaw (possLevel a w) w) = true)
    (hstat : ∀ a w w' x, possRel a w w' = true → possRel a w' x = possRel a w x)
    (hppi : ∀ a k w u, k ≤ level w → possLevel a w ≤ level u →
      possRel a w (projRaw (possLevel a w) u) = true →
      possLevel a (projRaw k w) ≤ level u ∧
        possRel a (projRaw k w) (projRaw (possLevel a (projRaw k w)) u) = true)
    (hppk : ∀ a k₁ w y, k₁ ≤ possLevel a w →
      ((∃ x, possRel a w x = true ∧ projRaw k₁ x = y) ↔ possRel a (projRaw k₁ w) y = true)) :
    Unawareness.Frame Ag :=
  let cl : CompleteLattice (SpaceElem (chainSpaces level)) := chainCompleteLattice hrep
  { World := W, spaces := chainSpaces level, instCompleteLattice := cl
    spaces_nonempty := by rintro ⟨_, ⟨k, rfl⟩⟩; exact ⟨rep k, hrep k⟩
    spaces_pairwiseDisjoint := by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne; rw [Function.onFun, Set.disjoint_left]
      exact fun _ hw₁ hw₂ ↦ hne (congrArg (chainSpaceSet level) (hw₁.symm.trans hw₂))
    sUnion_spaces := by
      ext w; simp only [chainSpaces, Set.sUnion_range, Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨level w, rfl⟩
    card_le_of_le {_ _} h :=
      Cardinal.mk_le_of_surjective (chainProj_surjective projRaw hproj_level hproj_surj h)
    proj h := chainProj projRaw hproj_level h
    proj_surjective h := chainProj_surjective projRaw hproj_level hproj_surj h
    proj_refl S := funext fun ⟨w, hw⟩ ↦ Subtype.ext (by
      change projRaw (chainIdx S) w = w; rw [← mem_chainSpace_iff.mp hw]; exact hproj_refl w)
    proj_comp {_ S' _} h₁ h₂ := funext fun ⟨w, hw⟩ ↦ Subtype.ext
      (hproj_comp _ (chainIdx S') w h₁ ((mem_chainSpace_iff.mp hw).symm ▸ h₂)).symm
    poss a w := { x | possRel a w x = true }
    confinement a {S' w} hw := by
      refine ⟨mkChainSpace level (possLevel a w), ?_, fun x hx ↦ ?_⟩
      · change chainIdx (mkChainSpace level (possLevel a w)) ≤ chainIdx S'
        rw [chainIdx_mkChainSpace hrep, ← mem_chainSpace_iff.mp hw]; exact hconf_le a w
      · rw [mem_chainSpace_iff, chainIdx_mkChainSpace hrep]; exact hconf_mem a w x hx
    gen_refl a w := by
      rw [@mem_spaceUpClosure_iff _ _ cl]
      let S := mkChainSpace level (possLevel a w)
      have hle : S ≤ mkChainSpace level (level w) := by
        change chainIdx S ≤ chainIdx _
        rw [chainIdx_mkChainSpace hrep, chainIdx_mkChainSpace hrep]; exact hconf_le a w
      refine ⟨S, mkChainSpace level (level w), hle, rfl, fun x hx ↦ ?_, ?_⟩
      · rw [mem_chainSpace_iff, chainIdx_mkChainSpace hrep]; exact hconf_mem a w x hx
      · change possRel a w (projRaw (chainIdx S) w) = true
        rw [chainIdx_mkChainSpace hrep]; exact hgen_refl a w
    stationarity a {w w'} hw' := by ext x; simp only [Set.mem_ofPred_eq, hstat a w w' x hw']
    proj_preserve_ignorance a {S S'} h w := by
      intro u hu; rw [@mem_spaceUpClosure_iff _ _ cl] at hu ⊢
      rcases hu with ⟨T₁, T₂, hT₁₂, huT₂, hsubT₁, hmem⟩
      have hT₁ : chainIdx T₁ = possLevel a w.1 :=
        (mem_chainSpace_iff.mp (hsubT₁ (hgen_refl a w.1))).symm.trans
          (hproj_level _ w.1 (hconf_le a w.1))
      have hle_u : possLevel a w.1 ≤ level u := hT₁ ▸ (mem_chainSpace_iff.mp huT₂).symm ▸ hT₁₂
      have hmem' : possRel a w.1 (projRaw (possLevel a w.1) u) = true := by
        change possRel a w.1 (projRaw (chainIdx T₁) u) = true at hmem; rwa [hT₁] at hmem
      obtain ⟨hle_wk, hrel_wk⟩ :=
        hppi a (chainIdx S) w.1 u ((mem_chainSpace_iff.mp w.2).symm ▸ h) hle_u hmem'
      let wk := projRaw (chainIdx S) w.1; let P := mkChainSpace level (possLevel a wk)
      have hPQ : P ≤ mkChainSpace level (level u) := by
        change chainIdx P ≤ chainIdx _
        rw [chainIdx_mkChainSpace hrep, chainIdx_mkChainSpace hrep]; exact hle_wk
      refine ⟨P, mkChainSpace level (level u), hPQ, rfl, fun x hx ↦ ?_, ?_⟩
      · rw [mem_chainSpace_iff, chainIdx_mkChainSpace hrep]; exact hconf_mem a wk x hx
      · change possRel a wk (projRaw (chainIdx P) u) = true
        rw [chainIdx_mkChainSpace hrep]; exact hrel_wk
    proj_preserve_knowledge a {S S' _} h₁ _ w hsub := by
      have hS' : chainIdx S' = possLevel a w.1 :=
        (mem_chainSpace_iff.mp (hsub (hgen_refl a w.1))).symm.trans
          (hproj_level _ w.1 (hconf_le a w.1))
      have hk₁ : chainIdx S ≤ possLevel a w.1 := hS' ▸ h₁
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      refine ⟨fun ⟨_, _, ⟨x, _, hx_poss, hEq⟩, rfl⟩ ↦
        (hppk a (chainIdx S) w.1 _ hk₁).mp ⟨x, hx_poss, congrArg Subtype.val hEq⟩, fun hy ↦ ?_⟩
      obtain ⟨x, hx_poss, hx_proj⟩ := (hppk a (chainIdx S) w.1 y hk₁).mpr hy
      exact ⟨y, mem_chainSpace_iff.mpr
        (hx_proj ▸ hproj_level _ x (hk₁.trans_eq (hconf_mem a w.1 x hx_poss).symm)),
        ⟨x, mem_chainSpace_iff.mpr (hS'.symm ▸ hconf_mem a w.1 x hx_poss), hx_poss,
          Subtype.ext hx_proj⟩, rfl⟩ }

private inductive AsymWorld : Type | botWorld | topTrue | topFalse deriving DecidableEq
private instance instFintypeAsymWorld : Fintype AsymWorld where
  elems := {.botWorld, .topTrue, .topFalse}
  complete := by rintro (_ | _ | _) <;> simp

private def asymLevel : AsymWorld → Fin 2 | .botWorld => 0 | .topTrue | .topFalse => 1
private def asymRep : Fin 2 → AsymWorld | 0 => .botWorld | 1 => .topTrue
private noncomputable instance instCompleteLatticeAsym :
    CompleteLattice (SpaceElem (chainSpaces asymLevel)) :=
  chainCompleteLattice (rep := asymRep) (by decide)
private def asymProjRaw : Fin 2 → AsymWorld → AsymWorld | 0, _ => .botWorld | 1, w => w
private def asymPossRel : Fin 1 → AsymWorld → AsymWorld → Bool
  | _, .botWorld, x | _, .topTrue, x => x == .botWorld | _, .topFalse, x => x == .topFalse
private def asymPossLevel : Fin 1 → AsymWorld → Fin 2
  | _, .botWorld | _, .topTrue => 0 | _, .topFalse => 1

private noncomputable abbrev asymFrame : Unawareness.Frame (Fin 1) :=
  mkChainFrame asymLevel asymRep asymProjRaw asymPossRel asymPossLevel
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private noncomputable abbrev topValHMS : Unawareness.Structure (Fin 1) ℕ :=
  ⟨asymFrame, fun _ ↦ Event.top asymFrame⟩

/-- On `Ag = Fin 1` and `At = ℕ`, there exists an HMS unawareness structure `M` in which
`{ S : M.Space | M.definedAtoms S = ∅ }` is empty and no state space has vocabulary contained in
`∅`. -/
theorem exists_hms_empty_exact_definedAtoms :
    ∃ M : Unawareness.Structure.{0, 0, 0} (Fin 1) ℕ,
      ({ S : M.Space | M.definedAtoms (S : Set M.World) = ∅ } : Set M.Space) = ∅ ∧
        ∀ S : M.Space, ¬ M.definedAtoms (S : Set M.World) ⊆ ∅ := by
  let M : Unawareness.Structure.{0, 0, 0} (Fin 1) ℕ := topValHMS
  refine ⟨M, ?_, fun S hsub ↦
    Set.notMem_empty 0 (hsub (M.mem_definedAtoms_space_iff.mpr (by simp [M])))⟩
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hEq ↦ Set.notMem_empty 0 (hEq ▸ M.mem_definedAtoms_space_iff.mpr (by simp [M]))

private noncomputable abbrev asymHMS : Unawareness.Structure (Fin 1) ℕ :=
  ⟨asymFrame, fun _ ↦ Event.ofSub asymFrame (mkChainSpace asymLevel 1) {.topTrue}
    (fun _ hx ↦ by cases hx; rfl)⟩

/-- On finite-agent, countable-atom carriers (`Ag = Fin 1`, `At = ℕ`), there exists a three-state,
two-space HMS unawareness structure `M` whose $L$-transform relation `lTransformRel M 0` relates
`w` to `v` without relating `v` to `w`, refuting unconditional symmetry
(`¬ (lTransform M).HasEquivRel`). -/
theorem exists_hms_lTransform_not_symm :
    ∃ (M : Unawareness.Structure.{0, 0, 0} (Fin 1) ℕ) (w v : (⊤ : M.Space)),
      (w, v) ∈ lTransformRel M 0 ∧ (v, w) ∉ lTransformRel M 0 ∧ ¬ (lTransform M).HasEquivRel := by
  let M : Unawareness.Structure.{0, 0, 0} (Fin 1) ℕ := asymHMS
  let w : (⊤ : M.Space) := ⟨.topTrue, rfl⟩; let v : (⊤ : M.Space) := ⟨.topFalse, rfl⟩
  have hrep : ∀ k, asymLevel (asymRep k) = k := by decide
  have hwv : (w, v) ∈ lTransformRel M 0 := by
    have hsub : M.poss 0 (w : M.World) ⊆ (mkChainSpace asymLevel 0 : Set M.World) :=
      fun x hx ↦ by cases x <;> first | rfl | exact False.elim (Bool.false_ne_true hx)
    rw [mem_lTransformRel_iff_of_poss_subset hsub]
    change asymPossRel 0 .topTrue
      (asymProjRaw (chainIdx (mkChainSpace asymLevel 0)) .topFalse) = true
    rw [chainIdx_mkChainSpace hrep]; decide
  have hvw : (v, w) ∉ lTransformRel M 0 := by
    have hsub : M.poss 0 (v : M.World) ⊆ (mkChainSpace asymLevel 1 : Set M.World) :=
      fun x hx ↦ by cases x <;> first | rfl | exact False.elim (Bool.false_ne_true hx)
    rw [mem_lTransformRel_iff_of_poss_subset hsub]
    change ¬ asymPossRel 0 .topFalse
      (asymProjRaw (chainIdx (mkChainSpace asymLevel 1)) .topTrue) = true
    rw [chainIdx_mkChainSpace hrep]; decide
  exact ⟨M, w, v, hwv, hvw, fun hEq ↦ hvw ((lTransform_hasEquivRel_iff_symm M).mp hEq 0 w v hwv)⟩

/-- Subjective state carrier of the Buyer-Owner HMS unawareness structure across $S_\emptyset$,
$S_{\{i\}}$, and $S_{\{i, \ell\}}$. -/
inductive FirmHMSWorld : Type
  /-- Unique state $\emptyset$ in the coarsest state space $S_\emptyset$. -/
  | emp
  /-- State $i$ in the intermediate state space $S_{\{i\}}$. -/
  | pos_i
  /-- State $\neg i$ in the intermediate state space $S_{\{i\}}$. -/
  | neg_i
  /-- Full-vocabulary state $w \in \{il, ni\_l, ni\_nl\}$ in $S_{\{i, \ell\}}$. -/
  | top (w : FirmWorld)
  deriving DecidableEq

private instance instFintypeFirmHMSWorld : Fintype FirmHMSWorld where
  elems := {.emp, .pos_i, .neg_i, .top .il, .top .ni_l, .top .ni_nl}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> simp

private def firmHMSLevel : FirmHMSWorld → Fin 3
  | .emp => 0 | .pos_i | .neg_i => 1 | .top _ => 2
private def firmHMSRep : Fin 3 → FirmHMSWorld | 0 => .emp | 1 => .pos_i | 2 => .top .il
private noncomputable instance instCompleteLatticeFirm :
    CompleteLattice (SpaceElem (chainSpaces firmHMSLevel)) :=
  chainCompleteLattice (rep := firmHMSRep) (by decide)
private def firmHMSProjRaw : Fin 3 → FirmHMSWorld → FirmHMSWorld
  | 0, _ | 1, .emp => .emp | 1, .pos_i | 1, .top .il => .pos_i
  | 1, .neg_i | 1, .top .ni_l | 1, .top .ni_nl => .neg_i | 2, w => w
private def firmHMSPossRel : FirmAgent → FirmHMSWorld → FirmHMSWorld → Bool
  | .buyer, .emp, x => x == .emp | .buyer, .pos_i, x => x == .pos_i
  | .buyer, .neg_i, x | .buyer, .top .ni_l, x | .buyer, .top .ni_nl, x => x == .neg_i
  | .buyer, .top .il, x => x == .top .il | .owner, w, x => firmHMSLevel x == firmHMSLevel w
private def firmHMSPossLevel : FirmAgent → FirmHMSWorld → Fin 3
  | .buyer, .emp => 0 | .buyer, .top .il => 2 | .owner, w => firmHMSLevel w
  | .buyer, .pos_i | .buyer, .neg_i | .buyer, .top .ni_l | .buyer, .top .ni_nl => 1

private noncomputable abbrev firmHMSFrame : Unawareness.Frame FirmAgent :=
  mkChainFrame firmHMSLevel firmHMSRep firmHMSProjRaw firmHMSPossRel firmHMSPossLevel
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma firmHMS_sub_i :
    ({.pos_i} : Set FirmHMSWorld) ⊆ (mkChainSpace firmHMSLevel 1 : Set FirmHMSWorld) :=
  fun _ hx ↦ by cases hx; rfl
private lemma firmHMS_sub_l :
    ({.top .il, .top .ni_l} : Set FirmHMSWorld) ⊆
      (mkChainSpace firmHMSLevel 2 : Set FirmHMSWorld) :=
  fun _ hx ↦ by rcases hx with rfl | rfl <;> rfl

private noncomputable abbrev firmHMSVal : FirmAtom → Event firmHMSFrame
  | .innovation => Event.ofSub firmHMSFrame (mkChainSpace firmHMSLevel 1) {.pos_i} firmHMS_sub_i
  | .lawsuit =>
      Event.ofSub firmHMSFrame (mkChainSpace firmHMSLevel 2) {.top .il, .top .ni_l} firmHMS_sub_l

private noncomputable abbrev firmHMS : Unawareness.Structure FirmAgent FirmAtom :=
  ⟨firmHMSFrame, firmHMSVal⟩

private lemma firmHMS_possSpace (a : FirmAgent) (u : FirmHMSWorld) :
    firmHMS.possSpace a u = mkChainSpace firmHMSLevel (firmHMSPossLevel a u) := by
  refine firmHMS.possSpace_eq_iff.mpr fun x hx ↦ ?_
  change firmHMSLevel x = firmHMSPossLevel a u; change firmHMSPossRel a u x = true at hx
  revert hx; cases a <;> rcases u with _ | _ | _ | (_ | _ | _) <;>
    rcases x with _ | _ | _ | (_ | _ | _) <;> decide

private lemma firmHMS_definedAtoms_one :
    firmHMS.definedAtoms (mkChainSpace firmHMSLevel 1 : Set FirmHMSWorld) = {.innovation} := by
  have hrep : ∀ k, firmHMSLevel (firmHMSRep k) = k := by decide
  ext p; rw [firmHMS.mem_definedAtoms_space_iff]; cases p
  · simp only [Set.mem_singleton_iff, iff_true]; exact (Event.ofSub_space _ _ _ _).le
  · simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
    rw [show (firmHMS.val .lawsuit).space = mkChainSpace firmHMSLevel 2 from
      Event.ofSub_space _ _ _ _]
    change ¬ chainIdx (mkChainSpace firmHMSLevel 2) ≤ chainIdx (mkChainSpace firmHMSLevel 1)
    rw [chainIdx_mkChainSpace hrep, chainIdx_mkChainSpace hrep]; decide

/-- Concrete HMS unawareness structure for the Buyer-Owner firm-trading scenario over the chain
$S_\emptyset \prec S_{\{i\}} \prec S_{\{i, \ell\}}$. -/
noncomputable def buyerOwnerHMS : Unawareness.Structure FirmAgent FirmAtom := firmHMS

/-- Canonical identification of `FirmHMSWorld` with `buyerOwnerHMS.World`. -/
noncomputable def buyerOwnerHMSWorld : FirmHMSWorld ≃ buyerOwnerHMS.World :=
  Equiv.refl FirmHMSWorld

/-- The $L$-transform of `buyerOwnerHMS` belongs to $\boldsymbol{KLM}_{EQ}$. -/
theorem buyerOwnerHMS_lTransform_hasEquivRel : (lTransform buyerOwnerHMS).HasEquivRel := by
  change (lTransform firmHMS).HasEquivRel; rw [lTransform_hasEquivRel_iff]
  have hrep : ∀ k, firmHMSLevel (firmHMSRep k) = k := by decide
  rintro a ⟨w, hw⟩ ⟨v, hv⟩ hwv
  have hw_top : firmHMSLevel w = 2 := hw; have hv_top : firmHMSLevel v = 2 := hv
  have hsub : firmHMS.poss a w ⊆
      (mkChainSpace firmHMSLevel (firmHMSPossLevel a w) : Set FirmHMSWorld) :=
    firmHMS_possSpace a w ▸ firmHMS.poss_subset_possSpace a w
  rw [mem_lTransformRel_iff_of_poss_subset hsub] at hwv
  change firmHMSPossRel a w
    (firmHMSProjRaw (chainIdx (mkChainSpace firmHMSLevel (firmHMSPossLevel a w))) v) = true at hwv
  rw [chainIdx_mkChainSpace hrep] at hwv; rw [firmHMS_possSpace a w, firmHMS_possSpace a v]
  apply congrArg (mkChainSpace firmHMSLevel)
  revert hw_top hv_top hwv
  cases a <;> rcases w with _ | _ | _ | (_ | _ | _) <;>
    rcases v with _ | _ | _ | (_ | _ | _) <;> decide

/-- Multi-valued state correspondence witness: the coarse state `neg_i` in $S_{\{i\}}$ corresponds
under $\ell$ to two distinct tagged top-space worlds `((top ni_l), {innovation})` and
`((top ni_nl), {innovation})` in $L(\mathsf{M})$. -/
theorem stateCorr_buyerOwnerHMS_neg_i_pair :
    ∃ u₁ u₂ : LatticeWorld (lTransformBase buyerOwnerHMS),
      u₁ ≠ u₂ ∧ u₁.2 = {.innovation} ∧ u₂.2 = {.innovation} ∧
        u₁ ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld .neg_i) ∧
        u₂ ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld .neg_i) := by
  change ∃ u₁ u₂ : LatticeWorld (lTransformBase firmHMS),
    u₁ ≠ u₂ ∧ u₁.2 = {.innovation} ∧ u₂.2 = {.innovation} ∧
      u₁ ∈ stateCorr firmHMS .neg_i ∧ u₂ ∈ stateCorr firmHMS .neg_i
  have hrep : ∀ k, firmHMSLevel (firmHMSRep k) = k := by decide
  have hsp : firmHMS.spaceOf .neg_i = mkChainSpace firmHMSLevel 1 :=
    firmHMS.spaceOf_eq_iff.mpr rfl
  let w₁ : (⊤ : firmHMS.Space) := ⟨.top .ni_l, rfl⟩
  let w₂ : (⊤ : firmHMS.Space) := ⟨.top .ni_nl, rfl⟩
  refine ⟨(w₁, {.innovation}), (w₂, {.innovation}), ?_, rfl, rfl, ?_, ?_⟩
  · intro h; cases congrArg (Subtype.val ∘ Prod.fst) h
  · rw [mem_stateCorr_iff]; refine ⟨by rw [hsp, firmHMS_definedAtoms_one], ?_⟩
    rw [proj_eq_of_base_eq hsp (le_top : firmHMS.spaceOf .neg_i ≤ ⊤)
      (le_top : mkChainSpace firmHMSLevel 1 ≤ ⊤) w₁]
    change firmHMSProjRaw (chainIdx (mkChainSpace firmHMSLevel 1)) (.top .ni_l) = .neg_i
    rw [chainIdx_mkChainSpace hrep]; rfl
  · rw [mem_stateCorr_iff]; refine ⟨by rw [hsp, firmHMS_definedAtoms_one], ?_⟩
    rw [proj_eq_of_base_eq hsp (le_top : firmHMS.spaceOf .neg_i ≤ ⊤)
      (le_top : mkChainSpace firmHMSLevel 1 ≤ ⊤) w₂]
    change firmHMSProjRaw (chainIdx (mkChainSpace firmHMSLevel 1)) (.top .ni_nl) = .neg_i
    rw [chainIdx_mkChainSpace hrep]; rfl

/-- Epistemic and awareness profile of `buyerOwnerHMS`: at `(i, ℓ)`, Buyer knows `i ∧ ℓ` and Owner
is aware of both `i` and `ℓ`; at `(¬i, ℓ)`, Buyer knows `¬i` and is unaware of `ℓ`. -/
theorem buyerOwnerHMS_epistemic_profile :
    buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld (.top .il))
        (.box .buyer ((Formula.var .innovation).and (.var .lawsuit))) ∧
      buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld (.top .il))
        ((Formula.var .innovation).aware .owner) ∧
      buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld (.top .il))
        ((Formula.var .lawsuit).aware .owner) ∧
      buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld (.top .ni_l))
        (.box .buyer (.neg (.var .innovation))) ∧
      buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld (.top .ni_l))
        ((Formula.var .lawsuit).unaware .buyer) := by
  change firmHMS.Satisfies (.top .il)
      (.box .buyer ((Formula.var .innovation).and (.var .lawsuit))) ∧
    firmHMS.Satisfies (.top .il) ((Formula.var .innovation).aware .owner) ∧
    firmHMS.Satisfies (.top .il) ((Formula.var .lawsuit).aware .owner) ∧
    firmHMS.Satisfies (.top .ni_l) (.box .buyer (.neg (.var .innovation))) ∧
    firmHMS.Satisfies (.top .ni_l) ((Formula.var .lawsuit).unaware .buyer)
  have hrep : ∀ k, firmHMSLevel (firmHMSRep k) = k := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Structure.satisfies_box]; intro w' hw'
    have hw_eq : w' = .top .il := by
      rcases w' with _ | _ | _ | (_ | _ | _) <;>
        first | rfl | exact False.elim (Bool.false_ne_true hw')
    subst hw_eq; rw [Structure.satisfies_and, Structure.satisfies_var, Structure.satisfies_var]
    refine ⟨?_, Event.mem_ofSub_iff.mpr (firmHMS.subset_upClosure firmHMS_sub_l (Or.inl rfl))⟩
    rw [Event.mem_ofSub_iff, firmHMS.upClosure_def, mem_spaceUpClosure_iff]
    have hle : mkChainSpace firmHMSLevel 1 ≤ mkChainSpace firmHMSLevel 2 := by
      change chainIdx _ ≤ chainIdx _
      rw [chainIdx_mkChainSpace hrep, chainIdx_mkChainSpace hrep]; decide
    refine ⟨mkChainSpace firmHMSLevel 1, mkChainSpace firmHMSLevel 2, hle, rfl, firmHMS_sub_i, ?_⟩
    change firmHMSProjRaw (chainIdx (mkChainSpace firmHMSLevel 1)) (.top .il) ∈ ({.pos_i} : Set _)
    rw [chainIdx_mkChainSpace hrep]; rfl
  · rw [Structure.satisfies_aware, firmHMS_possSpace .owner (.top .il)]
    change _ ⊆ firmHMS.definedAtoms ((⊤ : firmHMS.Space) : Set FirmHMSWorld)
    rw [firmHMS.definedAtoms_top]; exact Set.subset_univ _
  · rw [Structure.satisfies_aware, firmHMS_possSpace .owner (.top .il)]
    change _ ⊆ firmHMS.definedAtoms ((⊤ : firmHMS.Space) : Set FirmHMSWorld)
    rw [firmHMS.definedAtoms_top]; exact Set.subset_univ _
  · rw [Structure.satisfies_box]; intro w' hw'
    have hw_eq : w' = .neg_i := by
      rcases w' with _ | _ | _ | (_ | _ | _) <;>
        first | rfl | exact False.elim (Bool.false_ne_true hw')
    subst hw_eq
    have hsp : firmHMS.spaceOf .neg_i = mkChainSpace firmHMSLevel 1 :=
      firmHMS.spaceOf_eq_iff.mpr rfl
    rw [Structure.satisfies_neg, hsp, firmHMS_definedAtoms_one, Formula.atoms_var]
    refine ⟨Set.Subset.rfl, fun hsat ↦ ?_⟩; rw [Structure.satisfies_var] at hsat
    have hmem : FirmHMSWorld.neg_i ∈ ({.pos_i} : Set FirmHMSWorld) := by
      rw [← firmHMS.upClosure_inter_space firmHMS_sub_i]
      exact ⟨Event.mem_ofSub_iff.mp hsat, rfl⟩
    cases hmem
  · have hsp : firmHMS.spaceOf (.top .ni_l) = ⊤ := firmHMS.spaceOf_eq_iff.mpr rfl
    have hlvl : firmHMSPossLevel .buyer (.top .ni_l) = 1 := rfl
    rw [Structure.satisfies_unaware, hsp, firmHMS_possSpace .buyer (.top .ni_l), hlvl,
      firmHMS.definedAtoms_top, firmHMS_definedAtoms_one, Formula.atoms_var]
    exact ⟨Set.subset_univ _, fun h ↦ by cases Set.singleton_subset_iff.mp h⟩

/-- Projection-invariance obstruction for merging $(i, \ell)$ and $(\neg i, \ell)$ onto a single
state in a lawsuit-only space $S_{\{\ell\}}$: in any HMS unawareness structure `M` where `lawsuit`
is defined in `S_l` and `w_il, w_nil : ⊤` have equal projection in `S_l`, Buyer cannot be aware of
`lawsuit` at `w_il` while unaware of `lawsuit` at `w_nil`. -/
theorem no_buyer_hms_fig1_lawsuit_space (M : Unawareness.Structure FirmAgent FirmAtom)
    (S_l : M.Space) (w_il w_nil : (⊤ : M.Space))
    (hl : .lawsuit ∈ M.definedAtoms (S_l : Set M.World))
    (hproj : M.proj (le_top : S_l ≤ ⊤) w_il = M.proj (le_top : S_l ≤ ⊤) w_nil)
    (haw : M.Satisfies (w_il : M.World) ((Formula.var .lawsuit).aware .buyer)) :
    ¬ M.Satisfies (w_nil : M.World) ((Formula.var .lawsuit).unaware .buyer) := by
  have hsub : ((Formula.var .lawsuit).aware FirmAgent.buyer).atoms ⊆
      M.definedAtoms (S_l : Set M.World) := by
    rw [Formula.atoms_aware, Formula.atoms_var, Set.singleton_subset_iff]; exact hl
  have haw_proj : M.Satisfies (M.proj (le_top : S_l ≤ ⊤) w_nil)
      ((Formula.var .lawsuit).aware .buyer) :=
    hproj ▸ (M.satisfies_proj_iff (le_top : S_l ≤ ⊤) w_il hsub).mpr haw
  rw [Formula.unaware_def, Structure.satisfies_neg]
  exact fun ⟨_, hnot⟩ ↦ hnot ((M.satisfies_proj_iff (le_top : S_l ≤ ⊤) w_nil hsub).mp haw_proj)

end FiniteChainHMS

/-! ### Alternating Unravelling Transform to Equivalence Kripke Lattices -/

section UnravelTransform

variable {Ag : Type u} {At : Type v}

/-- Predicate defining reverse-chronological alternating possibility paths from `root` in an HMS
structure `M`. -/
def IsValidRevPath (M : Unawareness.Structure.{u, v, w} Ag At) (root : M.World) :
    List (Ag × M.World) → Prop
  | [] => True
  | [(a, x)] => x ∈ M.poss a root
  | (a, x) :: (b, y) :: rest =>
      a ≠ b ∧ x ∈ M.poss a y ∧ IsValidRevPath M root ((b, y) :: rest)
theorem isValidRevPath_def (M : Unawareness.Structure.{u, v, w} Ag At) (root : M.World)
    (l : List (Ag × M.World)) :
    IsValidRevPath M root l =
      match l with
      | [] => True
      | [(a, x)] => x ∈ M.poss a root
      | (a, x) :: (b, y) :: rest =>
          a ≠ b ∧ x ∈ M.poss a y ∧ IsValidRevPath M root ((b, y) :: rest) := by
  cases l with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp] theorem isValidRevPath_nil (M : Unawareness.Structure.{u, v, w} Ag At) (root : M.World) :
    IsValidRevPath M root [] := trivial
@[simp, grind =] theorem isValidRevPath_singleton {M : Unawareness.Structure.{u, v, w} Ag At}
    {root : M.World} {a : Ag} {x : M.World} :
    IsValidRevPath M root [(a, x)] ↔ x ∈ M.poss a root := Iff.rfl
@[simp, grind =] theorem isValidRevPath_cons_cons {M : Unawareness.Structure.{u, v, w} Ag At}
    {root : M.World} {a b : Ag} {x y : M.World} {rest : List (Ag × M.World)} :
    IsValidRevPath M root ((a, x) :: (b, y) :: rest) ↔
      a ≠ b ∧ x ∈ M.poss a y ∧ IsValidRevPath M root ((b, y) :: rest) := Iff.rfl

/-- Dropping the leading transition of a valid alternating path preserves validity. -/
theorem isValidRevPath_tail {M : Unawareness.Structure.{u, v, w} Ag At} {root : M.World}
    {p : Ag × M.World} {rest : List (Ag × M.World)}
    (h : IsValidRevPath M root (p :: rest)) : IsValidRevPath M root rest := by
  cases rest with | nil => trivial | cons _ _ => exact h.2.2

/-- World carrier of the alternating unravelling of an HMS unawareness structure `M`, consisting
of a `root` state together with a valid reverse-chronological alternating step list `revSteps`. -/
@[ext]
structure UnravelWorld (M : Unawareness.Structure.{u, v, w} Ag At) : Type (max u w) where
  /-- Initial state at the root of the unravelling path. -/
  root : M.World
  /-- Reverse-chronological list of alternating `(agent, state)` transitions. -/
  revSteps : List (Ag × M.World)
  /-- Witness that `revSteps` forms a valid alternating possibility path from `root`. -/
  valid : IsValidRevPath M root revSteps

/-- Every HMS structure has a nonempty unravelling world carrier via trivial zero-step paths. -/
instance instNonemptyUnravelWorld (M : Unawareness.Structure.{u, v, w} Ag At) :
    Nonempty (UnravelWorld M) :=
  let ⟨w⟩ := M.instNonemptyWorld; ⟨⟨w, [], isValidRevPath_nil M w⟩⟩

namespace UnravelWorld

variable {M : Unawareness.Structure.{u, v, w} Ag At}

/-- Zero-step unravelling world anchored at `w : M.World`. -/
def rootWorld (M : Unawareness.Structure.{u, v, w} Ag At) (w : M.World) : UnravelWorld M :=
  ⟨w, [], isValidRevPath_nil M w⟩
theorem rootWorld_def (M : Unawareness.Structure.{u, v, w} Ag At) (w : M.World) :
    rootWorld M w = ⟨w, [], isValidRevPath_nil M w⟩ := by rfl

/-- Current endpoint state in `M.World` represented by an unravelling path `γ`. -/
def curr (γ : UnravelWorld M) : M.World :=
  match γ.revSteps with | [] => γ.root | (_, x) :: _ => x
theorem curr_def (γ : UnravelWorld M) :
    γ.curr = match γ.revSteps with | [] => γ.root | (_, x) :: _ => x := by rfl
@[simp, grind =] theorem curr_mk_nil (root : M.World) (h : IsValidRevPath M root []) :
    (⟨root, [], h⟩ : UnravelWorld M).curr = root := by rfl
@[simp, grind =] theorem curr_mk_cons (root : M.World) (a : Ag) (x : M.World)
    (rest : List (Ag × M.World)) (h : IsValidRevPath M root ((a, x) :: rest)) :
    (⟨root, (a, x) :: rest, h⟩ : UnravelWorld M).curr = x := by rfl
@[simp, grind =] theorem curr_rootWorld (w : M.World) : (rootWorld M w).curr = w := by rfl

/-- Most recent agent label at the head of `γ.revSteps`, if any. -/
def headAgent (γ : UnravelWorld M) : Option Ag :=
  match γ.revSteps with | [] => none | (b, _) :: _ => some b
theorem headAgent_def (γ : UnravelWorld M) :
    γ.headAgent = match γ.revSteps with | [] => none | (b, _) :: _ => some b := by rfl
@[simp, grind =] theorem headAgent_rootWorld (w : M.World) :
    (rootWorld M w).headAgent = none := by rfl

/-- Canonical `a`-equivalence-class representative obtained by stripping a leading `a`-step when
present, and fixing `γ` otherwise. -/
noncomputable def anchor (a : Ag) (γ : UnravelWorld M) : UnravelWorld M :=
  match h : γ.revSteps with
  | [] => γ
  | (b, _) :: rest =>
      @ite _ (b = a) (Classical.propDecidable _)
        ⟨γ.root, rest, isValidRevPath_tail (h ▸ γ.valid)⟩ γ
theorem anchor_def (a : Ag) (γ : UnravelWorld M) :
    anchor a γ =
      match h : γ.revSteps with
      | [] => γ
      | (b, _) :: rest =>
          @ite _ (b = a) (Classical.propDecidable _)
            ⟨γ.root, rest, isValidRevPath_tail (h ▸ γ.valid)⟩ γ := by rfl
@[simp, grind =] theorem anchor_rootWorld (a : Ag) (w : M.World) :
    anchor a (rootWorld M w) = rootWorld M w := by rfl

/-- If `γ.headAgent ≠ some a`, then `anchor a γ = γ`. -/
theorem anchor_eq_self_of_headAgent_ne {a : Ag} {γ : UnravelWorld M}
    (hne : γ.headAgent ≠ some a) : anchor a γ = γ := by
  classical
  rcases γ with ⟨root, _ | ⟨⟨b, _⟩, tl⟩, valid⟩
  · rfl
  · change @ite _ (b = a) (Classical.propDecidable _) _ _ = _
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (congrArg some h))

/-- For every path `γ`, `(anchor a γ).headAgent ≠ some a`. -/
theorem anchor_headAgent_ne (a : Ag) (γ : UnravelWorld M) :
    (anchor a γ).headAgent ≠ some a := by
  classical
  rcases γ with ⟨root, _ | ⟨⟨b, x⟩, tl⟩, valid⟩
  · simp [anchor, headAgent]
  · by_cases hba : b = a
    · have hEq : anchor a ⟨root, (b, x) :: tl, valid⟩ =
          ⟨root, tl, isValidRevPath_tail valid⟩ := by
        change @ite _ (b = a) (Classical.propDecidable _) _ _ = _
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hba)
      rw [hEq]
      cases tl with
      | nil => simp [headAgent]
      | cons hd' _ =>
        simp only [headAgent, ne_eq, Option.some.injEq]
        exact fun hca ↦ valid.1 (hba.trans hca.symm)
    · have hEq : anchor a ⟨root, (b, x) :: tl, valid⟩ = ⟨root, (b, x) :: tl, valid⟩ := by
        change @ite _ (b = a) (Classical.propDecidable _) _ _ = _
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hba h)
      rw [hEq]; simp [headAgent, hba]

/-- `anchor a` is idempotent on all unravelling paths. -/
@[simp, grind =] theorem anchor_idem (a : Ag) (γ : UnravelWorld M) :
    anchor a (anchor a γ) = anchor a γ :=
  anchor_eq_self_of_headAgent_ne (anchor_headAgent_ne a γ)

/-- Extend `γ₀` (with `headAgent ≠ some a`) by an `a`-step to `x ∈ M.poss a γ₀.curr`. -/
def stepChild (γ₀ : UnravelWorld M) (a : Ag) (hne : γ₀.headAgent ≠ some a)
    (x : M.World) (hx : x ∈ M.poss a γ₀.curr) : UnravelWorld M where
  root := γ₀.root
  revSteps := (a, x) :: γ₀.revSteps
  valid := by
    rcases γ₀ with ⟨root, _ | ⟨⟨b, _⟩, _⟩, valid⟩
    · exact hx
    · exact ⟨fun h ↦ hne (congrArg some h.symm), hx, valid⟩
@[simp, grind =] theorem curr_stepChild (γ₀ : UnravelWorld M) (a : Ag)
    (hne : γ₀.headAgent ≠ some a) (x : M.World) (hx : x ∈ M.poss a γ₀.curr) :
    (stepChild γ₀ a hne x hx).curr = x := by rfl
@[simp, grind =] theorem anchor_stepChild (γ₀ : UnravelWorld M) (a : Ag)
    (hne : γ₀.headAgent ≠ some a) (x : M.World) (hx : x ∈ M.poss a γ₀.curr) :
    anchor a (stepChild γ₀ a hne x hx) = γ₀ := by
  classical
  rcases γ₀ with ⟨root, revSteps, valid⟩
  change @ite _ (a = a) (Classical.propDecidable _) _ _ = _
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot rfl)

/-- Every path `γ` is either equal to `anchor a γ` or steps from `(anchor a γ).curr` into
`M.poss a (anchor a γ).curr`. -/
theorem eq_anchor_or_curr_mem_poss (a : Ag) (γ : UnravelWorld M) :
    γ = anchor a γ ∨ γ.curr ∈ M.poss a (anchor a γ).curr := by
  classical
  rcases γ with ⟨root, _ | ⟨⟨b, x⟩, tl⟩, valid⟩
  · exact Or.inl rfl
  · by_cases hba : b = a
    · have hEq : anchor a ⟨root, (b, x) :: tl, valid⟩ =
          ⟨root, tl, isValidRevPath_tail valid⟩ := by
        change @ite _ (b = a) (Classical.propDecidable _) _ _ = _
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hba)
      rw [hEq]; right; subst hba
      cases tl with | nil => exact valid | cons _ _ => exact valid.2.1
    · have hEq : anchor a ⟨root, (b, x) :: tl, valid⟩ = ⟨root, (b, x) :: tl, valid⟩ := by
        change @ite _ (b = a) (Classical.propDecidable _) _ _ = _
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hba h)
      rw [hEq]; exact Or.inl rfl

/-- Any path `γ` shares the `a`-possibility set and space of `(anchor a γ).curr`. -/
theorem poss_curr_eq_poss_anchor (a : Ag) (γ : UnravelWorld M) :
    M.poss a γ.curr = M.poss a (anchor a γ).curr :=
  (eq_anchor_or_curr_mem_poss a γ).elim (fun h ↦ by rw [← h]) (M.stationarity a)
theorem possSpace_curr_eq_possSpace_anchor (a : Ag) (γ : UnravelWorld M) :
    M.possSpace a γ.curr = M.possSpace a (anchor a γ).curr :=
  (eq_anchor_or_curr_mem_poss a γ).elim (fun h ↦ by rw [← h]) M.possSpace_eq_of_mem_poss

end UnravelWorld

/-- Arbitrary lift of a state `x : M.World` to the maximal state space `⊤ : M.Space` via
surjectivity of `M.proj`. -/
noncomputable def liftTop (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World) :
    (⊤ : M.Space) :=
  Classical.choose (M.proj_surjective (le_top : M.spaceOf x ≤ ⊤) ⟨x, M.mem_spaceOf x⟩)
theorem liftTop_def (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World) :
    liftTop M x = Classical.choose
      (M.proj_surjective (le_top : M.spaceOf x ≤ ⊤) ⟨x, M.mem_spaceOf x⟩) := by rfl
@[simp, grind =] theorem proj_liftTop (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World) :
    (M.proj (le_top : M.spaceOf x ≤ ⊤) (liftTop M x) : M.World) = x :=
  congrArg Subtype.val
    (Classical.choose_spec (M.proj_surjective (le_top : M.spaceOf x ≤ ⊤) ⟨x, M.mem_spaceOf x⟩))

/-- Lifting any `x ∈ M.poss a w` to `⊤` produces an `lTransformRel M a`-successor of `w`. -/
theorem liftTop_mem_lTransformRel {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {w : (⊤ : M.Space)} {x : M.World} (hx : x ∈ M.poss a (w : M.World)) :
    (w, liftTop M x) ∈ lTransformRel M a := by
  have hsp : M.possSpace a (w : M.World) = M.spaceOf x :=
    (M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a (w : M.World) hx)).symm
  rw [mem_lTransformRel_iff, proj_eq_of_base_eq hsp
    (le_top : M.possSpace a (w : M.World) ≤ ⊤) (le_top : M.spaceOf x ≤ ⊤) (liftTop M x),
    proj_liftTop]
  exact hx

/-- Equivalence accessibility relation on `UnravelWorld M` induced by `UnravelWorld.anchor`. -/
def unravelRel (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    SetRel (UnravelWorld M) (UnravelWorld M) :=
  { q | UnravelWorld.anchor a q.1 = UnravelWorld.anchor a q.2 }
theorem unravelRel_def (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    unravelRel M a = { q | UnravelWorld.anchor a q.1 = UnravelWorld.anchor a q.2 } := by rfl
@[simp, grind =] theorem mem_unravelRel_iff {M : Unawareness.Structure.{u, v, w} Ag At} {a : Ag}
    {γ₁ γ₂ : UnravelWorld M} :
    (γ₁, γ₂) ∈ unravelRel M a ↔ UnravelWorld.anchor a γ₁ = UnravelWorld.anchor a γ₂ := by rfl

/-- Atomic valuation on `UnravelWorld M` pulled back along `liftTop M ∘ UnravelWorld.curr`. -/
def unravelVal (M : Unawareness.Structure.{u, v, w} Ag At) (p : At) : Set (UnravelWorld M) :=
  { γ | (liftTop M γ.curr : M.World) ∈ M.val p }
theorem unravelVal_def (M : Unawareness.Structure.{u, v, w} Ag At) (p : At) :
    unravelVal M p = { γ | (liftTop M γ.curr : M.World) ∈ M.val p } := by rfl
@[simp, grind =] theorem mem_unravelVal_iff {M : Unawareness.Structure.{u, v, w} Ag At} {p : At}
    {γ : UnravelWorld M} :
    γ ∈ unravelVal M p ↔ (liftTop M γ.curr : M.World) ∈ M.val p := by rfl

/-- Whenever atom `p` is defined in `M.spaceOf γ.curr`, `γ ∈ unravelVal M p` agrees with
`γ.curr ∈ M.val p`. -/
theorem mem_unravelVal_iff_of_mem_definedAtoms {M : Unawareness.Structure.{u, v, w} Ag At}
    {p : At} {γ : UnravelWorld M}
    (hp : p ∈ M.definedAtoms (M.spaceOf γ.curr : Set M.World)) :
    γ ∈ unravelVal M p ↔ γ.curr ∈ M.val p := by
  have hsub : (Formula.var p : Formula Ag At).atoms ⊆
      M.definedAtoms (M.spaceOf γ.curr : Set M.World) := by
    rw [Formula.atoms_var, Set.singleton_subset_iff]; exact hp
  have hiff := M.satisfies_proj_iff (le_top : M.spaceOf γ.curr ≤ ⊤) (liftTop M γ.curr) hsub
  rw [proj_liftTop, Structure.satisfies_var, Structure.satisfies_var] at hiff
  exact hiff.symm

/-- Underlying full-vocabulary Kripke structure of `unravelKLM M`. -/
noncomputable abbrev unravelBase (M : Unawareness.Structure.{u, v, w} Ag At) :
    FullKripke.{u, v, max u w} Ag At where
  World := UnravelWorld M
  rel := unravelRel M
  val p := unravelVal M p.1
@[simp, grind =] theorem unravelBase_valAt (M : Unawareness.Structure.{u, v, w} Ag At) (p : At) :
    (unravelBase M).valAt p = unravelVal M p := by rw [FullKripke.valAt_def]

/-- Awareness map on `LatticeWorld (unravelBase M)` intersecting `X` with
`M.definedAtoms (M.possSpace a γ.curr)`. -/
noncomputable def unravelAwareMap (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld (unravelBase M)) : LatticeWorld (unravelBase M) :=
  (u.1, u.2 ∩ M.definedAtoms (M.possSpace a u.1.curr : Set M.World))
theorem unravelAwareMap_def (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld (unravelBase M)) :
    unravelAwareMap M a u =
      (u.1, u.2 ∩ M.definedAtoms (M.possSpace a u.1.curr : Set M.World)) := by rfl
@[simp, grind =] theorem unravelAwareMap_apply (M : Unawareness.Structure.{u, v, w} Ag At)
    (a : Ag) (γ : UnravelWorld M) (X : Set At) :
    unravelAwareMap M a (γ, X) =
      (γ, X ∩ M.definedAtoms (M.possSpace a γ.curr : Set M.World)) := by rfl

/-- Verification that `unravelAwareMap M a` is an awareness map on `unravelBase M`. -/
theorem unravel_isAwarenessMap (M : Unawareness.Structure.{u, v, w} Ag At) (a : Ag) :
    IsAwarenessMap (unravelBase M) a (unravelAwareMap M a) := by
  refine (isAwarenessMap_inter_iff (unravelBase M) a
    (fun γ : UnravelWorld M ↦ M.definedAtoms (M.possSpace a γ.curr : Set M.World))).mpr ?_
  intro γ₁ γ₂ hrel
  have hrel' : UnravelWorld.anchor a γ₁ = UnravelWorld.anchor a γ₂ := hrel
  rw [UnravelWorld.possSpace_curr_eq_possSpace_anchor a γ₁,
    UnravelWorld.possSpace_curr_eq_possSpace_anchor a γ₂, hrel']

/-- Alternating unravelling Kripke lattice structure associated to any HMS unawareness structure
`M`. -/
noncomputable abbrev unravelKLM (M : Unawareness.Structure.{u, v, w} Ag At) :
    KripkeLattice.{u, v, max u w} Ag At where
  base := unravelBase M
  awareMap := unravelAwareMap M
  isAwarenessMap := unravel_isAwarenessMap M

/-- Every `unravelKLM M` has equivalence accessibility relations. -/
theorem unravelKLM_hasEquivRel (M : Unawareness.Structure.{u, v, w} Ag At) :
    (unravelKLM M).HasEquivRel := by
  rw [KripkeLattice.hasEquivRel_iff, KripkeFor.hasEquivRel_iff]
  exact fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Every `stepChild` of `γ₀ = anchor a γ` belongs to the `a`-information cell of `(γ, Y)`. -/
theorem stepChild_mem_latticeInfoCell (M : Unawareness.Structure.{u, v, w} Ag At)
    (a : Ag) (γ : UnravelWorld M) (Y : Set At)
    (x : M.World) (hx : x ∈ M.poss a (UnravelWorld.anchor a γ).curr) :
    (UnravelWorld.stepChild (UnravelWorld.anchor a γ) a
      (UnravelWorld.anchor_headAgent_ne a γ) x hx, Y) ∈
        latticeInfoCell (unravelBase M) a (γ, Y) := by
  rw [mem_latticeInfoCell_iff]
  refine ⟨rfl, ?_⟩
  change UnravelWorld.anchor a γ = UnravelWorld.anchor a _
  rw [UnravelWorld.anchor_stepChild]

end UnravelTransform

/-! ### Subsection 4.2: From Kripke Lattice Structures to HMS Structures -/

section HTransform

variable {Ag : Type u} {At : Type v}

/-- Collection $\mathcal{S} = \{W_X \mid X \subseteq At\}$ of restricted world sets of a Kripke
lattice structure `KL`. -/
def hTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Set (Set (LatticeWorld KL.base)) := Set.range (restrictedWorldSet KL.base)
theorem hTransformSpaces_def (KL : KripkeLattice.{u, v, w} Ag At) :
    hTransformSpaces KL = Set.range (restrictedWorldSet KL.base) := by rfl
@[simp, grind =] theorem mem_hTransformSpaces_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {s : Set (LatticeWorld KL.base)} :
    s ∈ hTransformSpaces KL ↔ ∃ X : Set At, restrictedWorldSet KL.base X = s := by rfl

/-- Possibility correspondence $\Pi_a(w_X) = I_a(\pi_a(w_X))$ of the $H$-transform. -/
def hTransformPoss (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld KL.base) : Set (LatticeWorld KL.base) :=
  latticeInfoCell KL.base a (KL.awareMap a u)
theorem hTransformPoss_def (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld KL.base) :
    hTransformPoss KL a u = latticeInfoCell KL.base a (KL.awareMap a u) := by rfl
@[simp, grind =] theorem mem_hTransformPoss_iff {KL : KripkeLattice.{u, v, w} Ag At} {a : Ag}
    {u v : LatticeWorld KL.base} :
    v ∈ hTransformPoss KL a u ↔ v ∈ latticeInfoCell KL.base a (KL.awareMap a u) := by rfl

/-- Carrier set $V_{H(\mathsf{K})}(p) = \{w_X \in \Omega_{\mathsf{K}} \mid p \in X \land
w \in V(p)\}$ of the $H$-transform valuation on atom $p$. -/
def hTransformValCarrier (KL : KripkeLattice.{u, v, w} Ag At) (p : At) :
    Set (LatticeWorld KL.base) := { u | p ∈ u.2 ∧ u.1 ∈ KL.base.valAt p }
theorem hTransformValCarrier_def (KL : KripkeLattice.{u, v, w} Ag At) (p : At) :
    hTransformValCarrier KL p = { u | p ∈ u.2 ∧ u.1 ∈ KL.base.valAt p } := by rfl
@[simp, grind =] theorem mem_hTransformValCarrier_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {p : At} {u : LatticeWorld KL.base} :
    u ∈ hTransformValCarrier KL p ↔ p ∈ u.2 ∧ u.1 ∈ KL.base.valAt p := by rfl

/-- Restricted world set $W_X$ packaged as an element of `SpaceElem (hTransformSpaces KL)`. -/
def mkHSpace (KL : KripkeLattice.{u, v, w} Ag At) (X : Set At) :
    SpaceElem (hTransformSpaces KL) :=
  ⟨restrictedWorldSet KL.base X, mem_hTransformSpaces_iff.mpr ⟨X, rfl⟩⟩
theorem mkHSpace_def (KL : KripkeLattice.{u, v, w} Ag At) (X : Set At) :
    mkHSpace KL X = ⟨restrictedWorldSet KL.base X, mem_hTransformSpaces_iff.mpr ⟨X, rfl⟩⟩ := by
  rfl

/-- Vocabulary subset $X \subseteq At$ recovered from $S \in \mathcal{S}$ in $H(\mathsf{K})$. -/
def hSpaceVocab (KL : KripkeLattice.{u, v, w} Ag At) (S : SpaceElem (hTransformSpaces KL)) :
    Set At := ⋃ u ∈ (S : Set (LatticeWorld KL.base)), u.2
theorem hSpaceVocab_def (KL : KripkeLattice.{u, v, w} Ag At)
    (S : SpaceElem (hTransformSpaces KL)) :
    hSpaceVocab KL S = ⋃ u ∈ (S : Set (LatticeWorld KL.base)), u.2 := by rfl
@[simp, grind =] theorem hSpaceVocab_mkHSpace (KL : KripkeLattice.{u, v, w} Ag At) (X : Set At) :
    hSpaceVocab KL (mkHSpace KL X) = X := by
  ext p; simp only [hSpaceVocab, mkHSpace, Set.mem_iUnion]; obtain ⟨w₀⟩ := KL.base.nonempty
  exact ⟨fun ⟨u, hu, hp⟩ ↦ (mem_restrictedWorldSet_iff.mp hu) ▸ hp,
    fun hp ↦ ⟨(w₀, X), mem_restrictedWorldSet_iff.mpr rfl, hp⟩⟩
@[simp, grind =] theorem mkHSpace_hSpaceVocab (KL : KripkeLattice.{u, v, w} Ag At)
    (S : SpaceElem (hTransformSpaces KL)) : mkHSpace KL (hSpaceVocab KL S) = S := by
  rcases S with ⟨_, ⟨X, rfl⟩⟩; exact congrArg (mkHSpace KL) (hSpaceVocab_mkHSpace KL X)
theorem mem_hSpace_iff {KL : KripkeLattice.{u, v, w} Ag At} {S : SpaceElem (hTransformSpaces KL)}
    {u : LatticeWorld KL.base} :
    u ∈ (S : Set (LatticeWorld KL.base)) ↔ u.2 = hSpaceVocab KL S := by
  conv_lhs => rw [← mkHSpace_hSpaceVocab KL S]
  exact mem_restrictedWorldSet_iff

/-- Inclusion preorder on `SpaceElem (hTransformSpaces KL)` induced by `hSpaceVocab`. -/
instance instPreorderHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Preorder (SpaceElem (hTransformSpaces KL)) := Preorder.lift (hSpaceVocab KL)
/-- Top space $W_{At}$ of `SpaceElem (hTransformSpaces KL)`. -/
instance instTopHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Top (SpaceElem (hTransformSpaces KL)) := ⟨mkHSpace KL Set.univ⟩
/-- Bottom space $W_\emptyset$ of `SpaceElem (hTransformSpaces KL)`. -/
instance instBotHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Bot (SpaceElem (hTransformSpaces KL)) := ⟨mkHSpace KL ∅⟩
/-- Binary join on `SpaceElem (hTransformSpaces KL)` given by vocabulary union. -/
instance instMaxHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Max (SpaceElem (hTransformSpaces KL)) :=
  ⟨fun S₁ S₂ ↦ mkHSpace KL (hSpaceVocab KL S₁ ∪ hSpaceVocab KL S₂)⟩
/-- Binary meet on `SpaceElem (hTransformSpaces KL)` given by vocabulary intersection. -/
instance instMinHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    Min (SpaceElem (hTransformSpaces KL)) :=
  ⟨fun S₁ S₂ ↦ mkHSpace KL (hSpaceVocab KL S₁ ∩ hSpaceVocab KL S₂)⟩
/-- Arbitrary supremum on `SpaceElem (hTransformSpaces KL)` given by vocabulary union. -/
instance instSupSetHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    SupSet (SpaceElem (hTransformSpaces KL)) := ⟨fun 𝒜 ↦ mkHSpace KL (⨆ S ∈ 𝒜, hSpaceVocab KL S)⟩
/-- Arbitrary infimum on `SpaceElem (hTransformSpaces KL)` given by vocabulary intersection. -/
instance instInfSetHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    InfSet (SpaceElem (hTransformSpaces KL)) := ⟨fun 𝒜 ↦ mkHSpace KL (⨅ S ∈ 𝒜, hSpaceVocab KL S)⟩

/-- Complete lattice structure on `SpaceElem (hTransformSpaces KL)` induced by vocabulary
inclusion via `mkHSpace` and `hSpaceVocab`. -/
instance instCompleteLatticeHTransformSpaces (KL : KripkeLattice.{u, v, w} Ag At) :
    CompleteLattice (SpaceElem (hTransformSpaces KL)) :=
  Function.Injective.completeLattice (hSpaceVocab KL)
    (fun S₁ S₂ h ↦ by rw [← mkHSpace_hSpaceVocab KL S₁, ← mkHSpace_hSpaceVocab KL S₂, h])
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)
    (fun _ _ ↦ hSpaceVocab_mkHSpace KL _) (fun _ _ ↦ hSpaceVocab_mkHSpace KL _)
    (fun _ ↦ hSpaceVocab_mkHSpace KL _) (fun _ ↦ hSpaceVocab_mkHSpace KL _)
    (hSpaceVocab_mkHSpace KL _) (hSpaceVocab_mkHSpace KL _)

/-- Projection map $r^{W_X}_{W_Y}(w, X) = (w, Y)$ on restricted world sets in $H(\mathsf{K})$. -/
def hTransformProj {KL : KripkeLattice.{u, v, w} Ag At}
    {S S' : SpaceElem (hTransformSpaces KL)} (_ : S ≤ S') (u : S') : S :=
  ⟨(u.1.1, hSpaceVocab KL S), mem_hSpace_iff.mpr rfl⟩
theorem hTransformProj_def {KL : KripkeLattice.{u, v, w} Ag At}
    {S S' : SpaceElem (hTransformSpaces KL)} (h : S ≤ S') (u : S') :
    hTransformProj h u = ⟨(u.1.1, hSpaceVocab KL S), mem_hSpace_iff.mpr rfl⟩ := by rfl
theorem hTransformProj_surjective {KL : KripkeLattice.{u, v, w} Ag At}
    {S S' : SpaceElem (hTransformSpaces KL)} (h : S ≤ S') :
    Function.Surjective (hTransformProj h) := fun v ↦
  ⟨⟨(v.1.1, hSpaceVocab KL S'), mem_hSpace_iff.mpr rfl⟩,
    Subtype.ext (Prod.ext rfl (mem_hSpace_iff.mp v.2).symm)⟩
theorem hTransformProj_refl {KL : KripkeLattice.{u, v, w} Ag At}
    (S : SpaceElem (hTransformSpaces KL)) : hTransformProj (le_refl S) = id :=
  funext fun u ↦ Subtype.ext (Prod.ext rfl (mem_hSpace_iff.mp u.2).symm)
theorem hTransformProj_comp {KL : KripkeLattice.{u, v, w} Ag At}
    {S S' S'' : SpaceElem (hTransformSpaces KL)} (h₁ : S ≤ S') (h₂ : S' ≤ S'') :
    hTransformProj (le_trans h₁ h₂) = hTransformProj h₁ ∘ hTransformProj h₂ := funext fun _ ↦ rfl

/-- Underlying HMS unawareness frame of $H(\mathsf{K})$ for any Kripke lattice structure `KL` with
equivalence accessibility relations. -/
noncomputable abbrev hTransformFrame (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel) :
    Unawareness.Frame.{u, max v w} Ag where
  World := LatticeWorld KL.base
  spaces := hTransformSpaces KL
  spaces_nonempty := by rintro ⟨_, ⟨X, rfl⟩⟩; exact restrictedWorldSet_nonempty KL.base X
  spaces_pairwiseDisjoint := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ hne
    exact restrictedWorldSet_disjoint KL.base fun hXY ↦ hne (congrArg _ hXY)
  sUnion_spaces := by
    ext u; simp only [hTransformSpaces, Set.sUnion_range, iUnion_restrictedWorldSet]
  card_le_of_le {_ _} h := Cardinal.mk_le_of_surjective (hTransformProj_surjective h)
  proj h := hTransformProj h
  proj_surjective h := hTransformProj_surjective h
  proj_refl := hTransformProj_refl
  proj_comp h₁ h₂ := hTransformProj_comp h₁ h₂
  poss := hTransformPoss KL
  confinement a {S' u} hu := by
    refine ⟨mkHSpace KL (KL.awareMap a u).2, ?_,
      latticeInfoCell_subset_restrictedWorldSet KL.base a (KL.awareMap a u)⟩
    change hSpaceVocab KL (mkHSpace KL (KL.awareMap a u).2) ⊆ hSpaceVocab KL S'
    rw [hSpaceVocab_mkHSpace, ← mem_hSpace_iff.mp hu]; exact KL.awareMap_snd_subset a u
  gen_refl a u := by
    have hBaseEq : KL.base.HasEquivRel := KripkeLattice.hasEquivRel_iff.mp hEq
    rw [mem_spaceUpClosure_iff]; let S := mkHSpace KL (KL.awareMap a u).2
    have hle : S ≤ mkHSpace KL u.2 := by
      change hSpaceVocab KL S ⊆ hSpaceVocab KL (mkHSpace KL u.2)
      rw [hSpaceVocab_mkHSpace, hSpaceVocab_mkHSpace]; exact KL.awareMap_snd_subset a u
    refine ⟨S, mkHSpace KL u.2, hle, mem_restrictedWorldSet_iff.mpr rfl,
      latticeInfoCell_subset_restrictedWorldSet KL.base a (KL.awareMap a u), ?_⟩
    change (u.1, hSpaceVocab KL S) ∈ latticeInfoCell KL.base a (KL.awareMap a u)
    rw [hSpaceVocab_mkHSpace, ((KL.isAwarenessMap a).apply_eq_fst_snd u).symm]
    exact hBaseEq.hasReflRel.self_mem_latticeInfoCell a (KL.awareMap a u)
  stationarity a {_ v} hv := by
    dsimp [hTransformPoss]; rw [KL.awareMap_eq_self_of_mem_infoCell hv]
    exact (KripkeLattice.hasEquivRel_iff.mp hEq).latticeInfoCell_eq_of_mem hv
  proj_preserve_ignorance a {S S'} h u := by
    have hBaseEq : KL.base.HasEquivRel := KripkeLattice.hasEquivRel_iff.mp hEq
    intro q hq; rw [mem_spaceUpClosure_iff] at hq ⊢
    rcases hq with ⟨T₁, T₂, hT₁₂, hqT₂, hsubT₁, hproj_mem⟩
    let X := hSpaceVocab KL S'; let Y := hSpaceVocab KL S
    have hu_eq : u.1 = (u.1.1, X) := Prod.ext rfl (mem_hSpace_iff.mp u.2)
    let Z := (KL.awareMap a (u.1.1, X)).2
    have hawX : KL.awareMap a (u.1.1, X) = (u.1.1, Z) :=
      (KL.isAwarenessMap a).apply_eq_self_snd u.1.1 X
    have hself_mem : (u.1.1, Z) ∈ hTransformPoss KL a u.1 := by
      rw [hu_eq, hTransformPoss_def, hawX]
      exact hBaseEq.hasReflRel.self_mem_latticeInfoCell a (u.1.1, Z)
    have hZ_eq : hSpaceVocab KL T₁ = Z := (mem_hSpace_iff.mp (hsubT₁ hself_mem)).symm
    have hZQ : Z ⊆ hSpaceVocab KL T₂ := hZ_eq ▸ hT₁₂
    have hrel : (u.1.1, q.1) ∈ KL.base.rel a := by
      have hp : (q.1, hSpaceVocab KL T₁) ∈ hTransformPoss KL a u.1 := hproj_mem
      rw [hu_eq, hTransformPoss_def, hawX, mem_latticeInfoCell_iff] at hp; exact hp.2
    have hawY : KL.awareMap a (u.1.1, Y) = (u.1.1, Y ∩ Z) :=
      (KL.isAwarenessMap a).no_surprises u.1.1 X Z hawX Y h
    let P := mkHSpace KL (Y ∩ Z)
    have hPT₂ : P ≤ T₂ := by
      change hSpaceVocab KL P ⊆ hSpaceVocab KL T₂
      rw [hSpaceVocab_mkHSpace]; exact Set.inter_subset_right.trans hZQ
    refine ⟨P, T₂, hPT₂, hqT₂, ?_, ?_⟩
    · change hTransformPoss KL a (u.1.1, Y) ⊆ _; rw [hTransformPoss_def, hawY]
      exact latticeInfoCell_subset_restrictedWorldSet KL.base a (u.1.1, Y ∩ Z)
    · change (q.1, hSpaceVocab KL P) ∈ hTransformPoss KL a (u.1.1, Y)
      rw [hTransformPoss_def, hawY, hSpaceVocab_mkHSpace, mem_latticeInfoCell_iff]
      exact ⟨rfl, hrel⟩
  proj_preserve_knowledge a {S S' S''} h₁ h₂ u hsub := by
    have hBaseEq : KL.base.HasEquivRel := KripkeLattice.hasEquivRel_iff.mp hEq
    let Z := hSpaceVocab KL S; let Y := hSpaceVocab KL S'; let X := hSpaceVocab KL S''
    have hZY : Z ⊆ Y := h₁; have hYX : Y ⊆ X := h₂
    have hu_eq : u.1 = (u.1.1, X) := Prod.ext rfl (mem_hSpace_iff.mp u.2)
    have hself_mem : KL.awareMap a u.1 ∈ hTransformPoss KL a u.1 :=
      hBaseEq.hasReflRel.self_mem_latticeInfoCell a (KL.awareMap a u.1)
    have hawY_snd : (KL.awareMap a u.1).2 = Y := mem_hSpace_iff.mp (hsub hself_mem)
    have hawX : KL.awareMap a (u.1.1, X) = (u.1.1, Y) := by
      rw [← hu_eq, ← hawY_snd]; exact (KL.isAwarenessMap a).apply_eq_fst_snd u.1
    have hawZ : KL.awareMap a (u.1.1, Z) = (u.1.1, Z) := by
      have hns := (KL.isAwarenessMap a).no_surprises u.1.1 X Y hawX Z (hZY.trans hYX)
      rwa [Set.inter_eq_self_of_subset_left hZY] at hns
    change Subtype.val '' _ = hTransformPoss KL a (u.1.1, Z)
    rw [hTransformPoss_def, hTransformPoss_def, hu_eq, hawX, hawZ]
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_latticeInfoCell_iff]
    constructor
    · rintro ⟨w₁, hw₁, ⟨v', _, ⟨_, hrel⟩, hproj⟩, rfl⟩
      exact ⟨mem_hSpace_iff.mp hw₁, (congrArg (fun z : S ↦ z.1.1) hproj : v'.1 = w₁.1) ▸ hrel⟩
    · rintro ⟨hvZ, hrel⟩; have hv_eq : v = (v.1, Z) := Prod.ext rfl hvZ; rw [hv_eq]
      exact ⟨(v.1, Z), mem_hSpace_iff.mpr rfl,
        ⟨(v.1, Y), mem_hSpace_iff.mpr rfl, ⟨rfl, hrel⟩, rfl⟩, rfl⟩

theorem hTransformBaseAtomSub (KL : KripkeLattice.{u, v, w} Ag At) (p : At) :
    { u : LatticeWorld KL.base | u.2 = {p} ∧ u.1 ∈ KL.base.valAt p } ⊆
      (mkHSpace KL {p} : Set (LatticeWorld KL.base)) :=
  fun _ hu ↦ mem_restrictedWorldSet_iff.mpr hu.1

/-- The $H$-transform of any Kripke lattice structure `KL` with equivalence accessibility
relations is an HMS unawareness structure. -/
noncomputable abbrev hTransform (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel) :
    Unawareness.Structure.{u, v, max v w} Ag At where
  toFrame := hTransformFrame KL hEq
  val p := Event.ofSub (hTransformFrame KL hEq) (mkHSpace KL {p})
    { u | u.2 = {p} ∧ u.1 ∈ KL.base.valAt p } (hTransformBaseAtomSub KL p)

/-- Restricted world set $W_X$ viewed as a state space of `hTransform KL hEq`. -/
def hTransformSpace (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel) (X : Set At) :
    (hTransform KL hEq).Space := mkHSpace KL X
theorem hTransformSpace_def (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel)
    (X : Set At) :
    ((hTransformSpace KL hEq X : (hTransform KL hEq).Space) : Set (LatticeWorld KL.base)) =
      restrictedWorldSet KL.base X := by rfl
@[simp, grind =] theorem mem_hTransformSpace_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {hEq : KL.HasEquivRel} {X : Set At} {u : LatticeWorld KL.base} :
    u ∈ ((hTransformSpace KL hEq X : (hTransform KL hEq).Space) : Set (LatticeWorld KL.base)) ↔
      u.2 = X := mem_restrictedWorldSet_iff

/-- Order isomorphism between `Set At` and `(hTransform KL hEq).Space`. -/
def hTransformSpaceOrderIso (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel) :
    Set At ≃o (hTransform KL hEq).Space where
  toFun := hTransformSpace KL hEq
  invFun := hSpaceVocab KL
  left_inv := hSpaceVocab_mkHSpace KL
  right_inv := mkHSpace_hSpaceVocab KL
  map_rel_iff' := by
    intro X Y; change hSpaceVocab KL (mkHSpace KL X) ⊆ hSpaceVocab KL (mkHSpace KL Y) ↔ X ⊆ Y
    rw [hSpaceVocab_mkHSpace, hSpaceVocab_mkHSpace]

@[simp, grind =] theorem hTransformSpace_le_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {hEq : KL.HasEquivRel} {X Y : Set At} :
    hTransformSpace KL hEq X ≤ hTransformSpace KL hEq Y ↔ X ⊆ Y :=
  (hTransformSpaceOrderIso KL hEq).map_rel_iff

@[simp, grind =] theorem hTransform_proj_coe {KL : KripkeLattice.{u, v, w} Ag At}
    {hEq : KL.HasEquivRel} {X Y : Set At}
    (h : hTransformSpace KL hEq Y ≤ hTransformSpace KL hEq X) (u : hTransformSpace KL hEq X) :
    ((hTransform KL hEq).proj h u : LatticeWorld KL.base) = (u.1.1, Y) :=
  Prod.ext rfl (hSpaceVocab_mkHSpace KL Y)

theorem hTransform_poss (KL : KripkeLattice.{u, v, w} Ag At) (hEq : KL.HasEquivRel) :
    (hTransform KL hEq).poss = hTransformPoss KL := by rfl

/-- The unique state space of a tagged world `u = (w, X)` in `hTransform KL hEq` is $W_X$. -/
@[simp, grind =] theorem hTransform_spaceOf (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (u : LatticeWorld KL.base) :
    (hTransform KL hEq).spaceOf u = hTransformSpace KL hEq u.2 :=
  (hTransform KL hEq).spaceOf_eq_iff.mpr (mem_restrictedWorldSet_iff.mpr rfl)

/-- Possibility space of agent `a` at `u` in `hTransform KL hEq` is $W_{(\pi_a(u)).2}$. -/
@[simp, grind =] theorem hTransform_possSpace (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (a : Ag) (u : LatticeWorld KL.base) :
    (hTransform KL hEq).possSpace a u = hTransformSpace KL hEq (KL.awareMap a u).2 :=
  (hTransform KL hEq).possSpace_eq_iff.mpr
    (latticeInfoCell_subset_restrictedWorldSet KL.base a (KL.awareMap a u))

/-- Base state space of `((hTransform KL hEq).val p)` is $W_{\{p\}}$. -/
theorem hTransform_val_space (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (p : At) :
    ((hTransform KL hEq).val p).space = hTransformSpace KL hEq {p} := Event.ofSub_space _ _ _ _

/-- Carrier of `((hTransform KL hEq).val p)` equals `hTransformValCarrier KL p`. -/
@[simp, grind =] theorem hTransform_val_carrier (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (p : At) :
    ((hTransform KL hEq).val p).carrier = hTransformValCarrier KL p := by
  ext u
  rw [Event.mem_carrier, Event.mem_ofSub_iff,
    (hTransform KL hEq).mem_upClosure_of_subset (hTransformBaseAtomSub KL p),
    mem_hTransformValCarrier_iff]
  have hsp := hTransform_spaceOf KL hEq u
  refine ⟨fun ⟨hle, _, hval⟩ ↦
    ⟨Set.singleton_subset_iff.mp (hTransformSpace_le_iff.mp (hsp ▸ hle)), hval⟩, fun ⟨hp, hval⟩ ↦
      ⟨hsp.symm ▸ hTransformSpace_le_iff.mpr (Set.singleton_subset_iff.mpr hp), ?_, hval⟩⟩
  change ((u.1, hSpaceVocab KL (mkHSpace KL {p})) : LatticeWorld KL.base).2 = {p}
  exact hSpaceVocab_mkHSpace KL {p}

/-- Membership in `(hTransform KL hEq).val p` holds iff `p ∈ u.2` and `u.1 ∈ KL.base.valAt p`. -/
@[simp, grind =] theorem mem_hTransform_val_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {hEq : KL.HasEquivRel} {p : At} {u : LatticeWorld KL.base} :
    u ∈ (hTransform KL hEq).val p ↔ p ∈ u.2 ∧ u.1 ∈ KL.base.valAt p := by
  rw [← Event.mem_carrier, hTransform_val_carrier, mem_hTransformValCarrier_iff]

/-- The defined-atom vocabulary of $W_X$ in `hTransform KL hEq` is $X$. -/
@[simp, grind =] theorem hTransform_definedAtoms_space (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (X : Set At) :
    (hTransform KL hEq).definedAtoms
      ((hTransformSpace KL hEq X : (hTransform KL hEq).Space) : Set (LatticeWorld KL.base)) =
        X := by
  ext p
  rw [(hTransform KL hEq).mem_definedAtoms_space_iff, hTransform_val_space,
    hTransformSpace_le_iff, Set.singleton_subset_iff]

/-- The defined-atom vocabulary at `spaceOf u` in `hTransform KL hEq` is `u.2`. -/
@[simp, grind =] theorem hTransform_definedAtoms_spaceOf (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (u : LatticeWorld KL.base) :
    (hTransform KL hEq).definedAtoms
      ((hTransform KL hEq).spaceOf u : Set (LatticeWorld KL.base)) = u.2 := by
  rw [hTransform_spaceOf, hTransform_definedAtoms_space]

end HTransform

end Papers.arxiv_2012_12982

end
