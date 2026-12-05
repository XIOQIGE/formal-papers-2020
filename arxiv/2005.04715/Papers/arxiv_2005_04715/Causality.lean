module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_04715.Machines

import Mathlib.Basic.Real.Basic

/-!
# $\varepsilon$-Extension, Inertiality, Totality, Determinism, and the Causal Trace Theorem

This module formalizes causal properties of $\mathsf{Int}$-sheaf morphisms and machines from
Chapters 2–4 and Appendix A.1 of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A
Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)*
(`arXiv:2005.04715v1`), under standard Lean axioms.

It constructs the $\varepsilon$-extension endofunctor $\mathrm{Ext}_\varepsilon$ and left
restriction $\lambda^\varepsilon$, the $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$
(together with the literal unswapped `naiveAdvanceMachine` for errata verification),
$\varepsilon$-inertiality, totality, determinism, bounded-step gluing criteria (`0 < δ ≤ ε`),
closure under series composition and products, span-isomorphism invariance, and the Causal Trace
Theorem establishing totality, determinism, and $\varepsilon$-inertiality of feedback traces
`Machine.trace` and unique trajectory existence for closed-loop traces `Machine.loopTrace`.

## Main declarations

* `Papers.arxiv_2005_04715.addShiftFunctor`, `Papers.arxiv_2005_04715.extFunctor`,
  `Papers.arxiv_2005_04715.extRestr`, `Papers.arxiv_2005_04715.extShift`:
  $\varepsilon$-extension on $\widetilde{\mathsf{Int}}$, left restriction $\lambda^\varepsilon$,
  and right-shift projection.
* `Papers.arxiv_2005_04715.delayMachine`, `Papers.arxiv_2005_04715.naiveAdvanceMachine`:
  the causal $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$ and its unswapped
  $\varepsilon$-advance counterpart.
* `Papers.arxiv_2005_04715.IsEpsInertialMorph`, `Papers.arxiv_2005_04715.IsInertialMorph`,
  `Papers.arxiv_2005_04715.Machine.IsEpsInertial`, `Papers.arxiv_2005_04715.Machine.IsInertial`:
  $\varepsilon$-inertiality and inertiality for sheaf morphisms and machines, monotonicity in
  $\varepsilon$, and non-inertiality of identity machines.
* `Papers.arxiv_2005_04715.totalPullbackMap`, `Papers.arxiv_2005_04715.IsTotalMorph`,
  `Papers.arxiv_2005_04715.IsDeterministicMorph`, `Papers.arxiv_2005_04715.isTotalMorph_iff_le`,
  `Papers.arxiv_2005_04715.isDeterministicMorph_iff_le`: totality and determinism via the
  pullback map $h^\varepsilon_0$, arbitrary-duration extension characterizations, and reduction to
  bounded steps $0 < \delta \le \varepsilon$.
* `Papers.arxiv_2005_04715.Machine.IsInputTotal`,
  `Papers.arxiv_2005_04715.Machine.IsInputDeterministic`,
  `Papers.arxiv_2005_04715.Machine.IsTotal`,
  `Papers.arxiv_2005_04715.Machine.IsDeterministic`: input-level and full causal machine
  predicates and their closure under machine operations and span isomorphisms.
* `Papers.arxiv_2005_04715.Machine.trace_isTotalFin`,
  `Papers.arxiv_2005_04715.Machine.trace_isDeterministicFin`,
  `Papers.arxiv_2005_04715.Machine.trace_isEpsInertial`,
  `Papers.arxiv_2005_04715.Machine.loopTrace_existsUnique_section`: the Causal Trace Theorem for
  feedback and closed-loop machines.

## Source correspondence

* Section 2, Remark  and Example
  (`20_background.tex` lines 84–88, 116–130): `delayMachine`, `naiveAdvanceMachine`,
  `isTotalMorph_iff_forall_length`, `isDeterministicMorph_iff_forall_length`,
  `delayMachine_isEpsInertial`, `delayMachine_isTotalFin`, `delayMachine_isDeterministicFin`,
  `Machine.comp_delayMachine_isEpsInertial`, `Machine.not_isInertial_id_of_exists_ne`.
* Section 4, closed-loop trace Remark (`40_examples.tex` lines 202–210):
  `Machine.trace_isTotalFin`, `Machine.trace_isDeterministicFin`, `Machine.trace_isEpsInertial`,
  `Machine.loopTrace_existsUnique_section`.
* Appendix A.1, Definitions ($\varepsilon$-extension, $\varepsilon$-inertial sheaf, Total and
  deterministic sheaves), Definition , and Discussion
  (`60_appendix.tex` lines 307–356): `extFunctor`, `extRestr`, `IsEpsInertialMorph`,
  `IsInertialMorph`, `Machine.IsEpsInertial`, `Machine.IsInertial`, `totalPullbackMap`,
  `IsTotalMorph`, `IsDeterministicMorph`, `Machine.IsInputTotal`, `Machine.IsInputDeterministic`,
  `Machine.IsTotal`, `Machine.IsDeterministic`.

## Formalization Notes

* $\varepsilon$-delay machine: $\mathrm{Del}^A_\varepsilon$ requires
  $f^{\mathrm{in}}(a) = a|_{[\varepsilon, \ell + \varepsilon]}$ and
  $f^{\mathrm{out}}(a) = a|_{[0, \ell]}$ (`delayMachine`) so that the output lags the input by
  $\varepsilon$ and the machine is $\varepsilon$-inertial, input-total, and input-deterministic;
  the literal unswapped projections (`naiveAdvanceMachine`) define an $\varepsilon$-advance.
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

section ExtensionAndDelay

universe u

private lemma app_congr_caus {S T : IntSheaf.{u}} {f g : S ⟶ T} (h : f = g)
    (x : IntervalCatᵒᵖ) (s : S.obj.obj x) : f.hom.app x s = g.hom.app x s :=
  congrArg (fun m ↦ m.hom.app x s) h

private lemma presheaf_map_eq_of_phase {P : IntPresheaf.{u}} {x y : IntervalCat}
    {f g : x ⟶ y} (h : f.phase = g.phase) (s : P.obj (op y)) : P.map f.op s = P.map g.op s := by
  have hfg : f = g := IntervalCat.hom_ext h; subst hfg; rfl

private lemma presheaf_map_eq_self_of_phase_zero {P : IntPresheaf.{u}} {x : IntervalCat}
    {f : x ⟶ x} (h : f.phase = 0) (s : P.obj (op x)) : P.map f.op s = s := by
  have hf : f = 𝟙 x := IntervalCat.hom_ext (by simpa using h)
  rw [hf, op_id, P.map_id]; rfl

private def castLen (P : IntPresheaf.{u}) {ℓ₁ ℓ₂ : ℝ≥0} (h : ℓ₁ = ℓ₂)
    (s : P.obj (op (IntervalCat.mk ℓ₁))) : P.obj (op (IntervalCat.mk ℓ₂)) :=
  P.map (eqToHom (congrArg IntervalCat.mk h.symm)).op s

@[simp] private lemma eqToHom_phase {x y : IntervalCat} (h : x = y) : (eqToHom h).phase = 0 := by
  subst h; rfl

private lemma presheaf_map_map (P : IntPresheaf.{u}) {x y z : IntervalCat}
    (f : x ⟶ y) (g : y ⟶ z) (s : P.obj (op z)) :
    P.map f.op (P.map g.op s) = P.map (f ≫ g).op s := by
  change (P.map g.op ≫ P.map f.op) s = P.map (f ≫ g).op s; rw [← P.map_comp, ← op_comp]

private lemma castLen_cancel (P : IntPresheaf.{u}) {ℓ₁ ℓ₂ : ℝ≥0} (h : ℓ₁ = ℓ₂)
    (s : P.obj (op (IntervalCat.mk ℓ₁))) : castLen P h.symm (castLen P h s) = s := by
  change (P.map (eqToHom (congrArg IntervalCat.mk h.symm)).op ≫
    P.map (eqToHom (congrArg IntervalCat.mk h)).op) s = s
  rw [← P.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, P.map_id]; rfl

private lemma map_castLen (P : IntPresheaf.{u}) {ℓ₁ ℓ₂ ℓ' : ℝ≥0} (h : ℓ₁ = ℓ₂)
    (f : IntervalCat.mk ℓ' ⟶ IntervalCat.mk ℓ₂) (s : P.obj (op (IntervalCat.mk ℓ₁))) :
    P.map f.op (castLen P h s) = P.map (f ≫ eqToHom (congrArg IntervalCat.mk h.symm)).op s := by
  change (P.map (eqToHom (congrArg IntervalCat.mk h.symm)).op ≫ P.map f.op) s = _
  rw [← P.map_comp, ← op_comp]

private lemma hom_app_castLen {S T : IntSheaf.{u}} (f : S ⟶ T) {ℓ₁ ℓ₂ : ℝ≥0} (h : ℓ₁ = ℓ₂)
    (s : S.obj.obj (op (IntervalCat.mk ℓ₁))) :
    f.hom.app (op (IntervalCat.mk ℓ₂)) (castLen S.obj h s) =
      castLen T.obj h (f.hom.app (op (IntervalCat.mk ℓ₁)) s) := by
  have hnat := ConcreteCategory.congr_hom
    (f.hom.naturality (eqToHom (congrArg IntervalCat.mk h.symm)).op) s
  dsimp only [types_comp_apply, castLen] at hnat ⊢; exact hnat

/-- Right-shift functor $\ell \mapsto \ell + \varepsilon$ on `IntervalCat`. -/
abbrev addShiftFunctor (ε : ℝ≥0) : IntervalCat ⥤ IntervalCat where
  obj ℓ := IntervalCat.mk (ℓ.length + ε)
  map {X Y} f := ⟨IntervalHom.phase f, by
    calc IntervalHom.phase f + (X.length + ε)
        = (IntervalHom.phase f + X.length) + ε := by abel
      _ ≤ Y.length + ε := add_le_add_left (IntervalHom.le f) ε⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

lemma addShiftFunctor_obj (ε : ℝ≥0) (ℓ : IntervalCat) :
    (addShiftFunctor ε).obj ℓ = IntervalCat.mk (ℓ.length + ε) := by rfl

lemma addShiftFunctor_map_phase (ε : ℝ≥0) {X Y : IntervalCat} (f : X ⟶ Y) :
    ((addShiftFunctor ε).map f).phase = f.phase := by rfl

/-- The $\varepsilon$-extension presheaf $\mathrm{Ext}_\varepsilon(A)(\ell) = A(\ell + \varepsilon)$
obtained by precomposing with `addShiftFunctor ε`. -/
abbrev extPresheaf (ε : ℝ≥0) (A : IntPresheaf.{u}) : IntPresheaf.{u} :=
  (addShiftFunctor ε).op ⋙ A

/-- The $\varepsilon$-extension of any $\mathsf{Int}$-sheaf is again an $\mathsf{Int}$-sheaf. -/
instance instIsIntSheafExtPresheaf (ε : ℝ≥0) (A : IntSheaf.{u}) :
    IsIntSheaf (extPresheaf ε A.obj) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₁ : A.obj.obj (op (IntervalCat.mk (ℓ + ε))) := p
    let p₁' : A.obj.obj (op (IntervalCat.mk (ℓ' + ε))) := p'
    let p₂ : A.obj.obj (op (IntervalCat.mk ℓ')) :=
      A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op p₁'
    have hcompA : A.obj.Compatible p₁ p₂ := by
      rw [IntPresheaf.compatible_def]
      have hstep : A.obj.map (IntervalHom.rightEnd (0 + ε)).op
          (A.obj.map ((addShiftFunctor ε).map (IntervalHom.rightEnd ℓ)).op p₁) =
          A.obj.map (IntervalHom.rightEnd (0 + ε)).op
            (A.obj.map ((addShiftFunctor ε).map (IntervalHom.leftEnd ℓ')).op p₁') :=
        congrArg (A.obj.map (IntervalHom.rightEnd (0 + ε)).op) hcompat
      dsimp only [p₂]; rw [presheaf_map_map, presheaf_map_map] at hstep; rw [presheaf_map_map]
      exact (presheaf_map_eq_of_phase (by simp [add_comm]) p₁).symm.trans
        (hstep.trans (presheaf_map_eq_of_phase (by simp) p₁'))
    let q₀ : A.obj.obj (op (IntervalCat.mk ((ℓ + ε) + ℓ'))) := A.glue hcompA
    have helen : (ℓ + ε) + ℓ' = (ℓ + ℓ') + ε := by abel
    refine ⟨castLen A.obj helen q₀, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
    · change A.obj.map ((addShiftFunctor ε).map (IntervalHom.leftIncl ℓ ℓ')).op
        (castLen A.obj helen q₀) = p₁
      rw [map_castLen]
      exact (presheaf_map_eq_of_phase (by simp) q₀).trans (A.glue_left hcompA)
    · change A.obj.map ((addShiftFunctor ε).map (IntervalHom.rightIncl ℓ ℓ')).op
        (castLen A.obj helen q₀) = p₁'
      rw [map_castLen]
      let r₀ : A.obj.obj (op (IntervalCat.mk (ℓ' + ε))) :=
        A.obj.map ((addShiftFunctor ε).map (IntervalHom.rightIncl ℓ ℓ') ≫
          eqToHom (congrArg IntervalCat.mk helen.symm)).op q₀
      change r₀ = p₁'
      have hrc : castLen A.obj (add_comm ℓ' ε) r₀ = castLen A.obj (add_comm ℓ' ε) p₁' := by
        apply A.section_ext (ℓ := ε) (ℓ' := ℓ')
        · rw [map_castLen, map_castLen]; dsimp only [r₀]; rw [presheaf_map_map]
          have h1 : A.obj.map ((IntervalHom.leftIncl ε ℓ' ≫
                eqToHom (congrArg IntervalCat.mk (add_comm ℓ' ε).symm)) ≫
                ((addShiftFunctor ε).map (IntervalHom.rightIncl ℓ ℓ') ≫
                  eqToHom (congrArg IntervalCat.mk helen.symm))).op q₀ =
              castLen A.obj (zero_add ε)
                (A.obj.map ((addShiftFunctor ε).map (IntervalHom.rightEnd ℓ)).op p₁) := by
            calc _ = A.obj.map (IntervalHom.mk' (ℓ' := ε) (ℓ := ℓ + ε) ℓ (by simp [add_comm]) ≫
                  IntervalHom.leftIncl (ℓ + ε) ℓ').op q₀ := presheaf_map_eq_of_phase (by simp) q₀
              _ = castLen A.obj (zero_add ε)
                    (A.obj.map ((addShiftFunctor ε).map (IntervalHom.rightEnd ℓ)).op p₁) := by
                  rw [← presheaf_map_map, A.glue_left hcompA]
                  dsimp only [castLen]; rw [presheaf_map_map]
                  exact presheaf_map_eq_of_phase (by simp) p₁
          have h2 : castLen A.obj (zero_add ε)
                (A.obj.map ((addShiftFunctor ε).map (IntervalHom.leftEnd ℓ')).op p₁') =
              A.obj.map (IntervalHom.leftIncl ε ℓ' ≫
                eqToHom (congrArg IntervalCat.mk (add_comm ℓ' ε).symm)).op p₁' := by
            dsimp only [castLen]; rw [presheaf_map_map]
            exact presheaf_map_eq_of_phase (by simp) p₁'
          exact h1.trans ((congrArg (castLen A.obj (zero_add ε)) hcompat).trans h2)
        · rw [map_castLen, map_castLen]; dsimp only [r₀]; rw [presheaf_map_map]
          have hgr : A.obj.map (IntervalHom.rightIncl (ℓ + ε) ℓ').op q₀ = p₂ :=
            A.glue_right hcompA
          exact (presheaf_map_eq_of_phase (by simp [add_comm]) q₀).trans
            (hgr.trans (presheaf_map_eq_of_phase (by simp) p₁'))
      calc r₀ = castLen A.obj (add_comm ℓ' ε).symm (castLen A.obj (add_comm ℓ' ε) r₀) :=
            (castLen_cancel A.obj (add_comm ℓ' ε) r₀).symm
        _ = castLen A.obj (add_comm ℓ' ε).symm (castLen A.obj (add_comm ℓ' ε) p₁') := by rw [hrc]
        _ = p₁' := castLen_cancel A.obj (add_comm ℓ' ε) p₁'
    · let q₁' : A.obj.obj (op (IntervalCat.mk ((ℓ + ℓ') + ε))) := q'
      have hq'₀ : castLen A.obj helen.symm q₁' = q₀ := by
        apply A.glue_unique hcompA
        · rw [map_castLen]; exact (presheaf_map_eq_of_phase (by simp) q₁').trans hq'l
        · rw [map_castLen]; dsimp only [p₂]
          calc A.obj.map (IntervalHom.rightIncl (ℓ + ε) ℓ' ≫
                eqToHom (congrArg IntervalCat.mk helen)).op q₁' =
              A.obj.map (IntervalHom.mk' ε (by simp [add_comm]) ≫
                (addShiftFunctor ε).map (IntervalHom.rightIncl ℓ ℓ')).op q₁' :=
                presheaf_map_eq_of_phase (by simp [add_comm]) q₁'
            _ = A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op p₁' := by
                rw [← presheaf_map_map]; exact congrArg _ hq'r
      calc q₁' = castLen A.obj helen (castLen A.obj helen.symm q₁') :=
            (castLen_cancel A.obj helen.symm q₁').symm
        _ = castLen A.obj helen q₀ := by rw [hq'₀]

/-- The $\varepsilon$-extension endofunctor $\mathrm{Ext}_\varepsilon : \widetilde{\mathsf{Int}}
\to \widetilde{\mathsf{Int}}$. -/
@[expose] def extFunctor (ε : ℝ≥0) : IntSheaf.{u} ⥤ IntSheaf.{u} where
  obj A := IntSheaf.mk (extPresheaf ε A.obj)
  map f := IntSheaf.homMk (Functor.whiskerLeft (addShiftFunctor ε).op f.hom)
  map_id _ := by ext ℓ x; rfl
  map_comp _ _ := by ext ℓ x; rfl

@[simp] lemma extFunctor_obj_obj (ε : ℝ≥0) (A : IntSheaf.{u}) (x : IntervalCatᵒᵖ) :
    ((extFunctor ε).obj A).obj.obj x = A.obj.obj (op (IntervalCat.mk (x.unop.length + ε))) := by rfl

@[simp] lemma extFunctor_map_app (ε : ℝ≥0) {A B : IntSheaf.{u}} (f : A ⟶ B) (x : IntervalCatᵒᵖ)
    (a : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε)))) :
    ((extFunctor ε).map f).hom.app x a =
      f.hom.app (op (IntervalCat.mk (x.unop.length + ε))) a := by rfl

/-- Left-restriction natural transformation $\lambda^\varepsilon : \mathrm{Ext}_\varepsilon \to
\mathrm{Id}_{\widetilde{\mathsf{Int}}}$, sending $a \in A(\ell + \varepsilon)$ to
$a|_{[0, \ell]}$. -/
@[expose] def extRestr (ε : ℝ≥0) : extFunctor.{u} ε ⟶ 𝟭 IntSheaf.{u} where
  app A := IntSheaf.homMk
    { app := fun x ↦ ↾fun a ↦ A.obj.map (IntervalHom.leftIncl x.unop.length ε).op a
      naturality := fun ⦃x y⦄ f ↦ by
        ext a; let a₀ : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε))) := a
        change A.obj.map (IntervalHom.leftIncl y.unop.length ε).op
            (A.obj.map ((addShiftFunctor ε).map f.unop).op a₀) =
          A.obj.map f (A.obj.map (IntervalHom.leftIncl x.unop.length ε).op a₀)
        rw [presheaf_map_map, ← Quiver.Hom.op_unop f, presheaf_map_map]
        exact presheaf_map_eq_of_phase (by simp) a₀ }
  naturality ⦃A B⦄ f := by
    ext ℓ a
    exact ConcreteCategory.congr_hom (f.hom.naturality (IntervalHom.leftIncl ℓ ε).op).symm a

lemma extRestr_app_app (ε : ℝ≥0) (A : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (a : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε)))) :
    ((extRestr ε).app A).hom.app x a = A.obj.map (IntervalHom.leftIncl x.unop.length ε).op a := rfl

/-- Left-restriction natural transformation $\mathrm{Ext}_\varepsilon \to \mathrm{Ext}_\delta$ for
$\delta \le \varepsilon$, sending $a \in A(\ell + \varepsilon)$ to $a|_{[0, \ell + \delta]}$. -/
@[expose] def extMono {δ ε : ℝ≥0} (h : δ ≤ ε) : extFunctor.{u} ε ⟶ extFunctor.{u} δ where
  app A := IntSheaf.homMk
    { app := fun x ↦ ↾fun a ↦
        A.obj.map (IntervalHom.mk' 0 ((zero_add _).trans_le (add_le_add_right h _))).op a
      naturality := fun ⦃x y⦄ f ↦ by
        ext a; let a₀ : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε))) := a
        change A.obj.map (IntervalHom.mk' 0 ((zero_add _).trans_le (add_le_add_right h _))).op
            (A.obj.map ((addShiftFunctor ε).map f.unop).op a₀) =
          A.obj.map ((addShiftFunctor δ).map f.unop).op
            (A.obj.map (IntervalHom.mk' 0 ((zero_add _).trans_le (add_le_add_right h _))).op a₀)
        rw [presheaf_map_map, presheaf_map_map]; exact presheaf_map_eq_of_phase (by simp) a₀ }
  naturality ⦃A B⦄ f := by
    ext ℓ a
    exact ConcreteCategory.congr_hom
      (f.hom.naturality
        (IntervalHom.mk' 0 ((zero_add (ℓ + δ)).trans_le (add_le_add_right h ℓ))).op).symm a

@[simp, reassoc] lemma extMono_app_extRestr {δ ε : ℝ≥0} (h : δ ≤ ε) (A : IntSheaf.{u}) :
    (extMono h).app A ≫ (extRestr δ).app A = (extRestr ε).app A := by
  ext ℓ a; let a₀ : A.obj.obj (op (IntervalCat.mk (ℓ + ε))) := a
  change A.obj.map (IntervalHom.leftIncl ℓ δ).op
      (A.obj.map (IntervalHom.mk' 0 ((zero_add _).trans_le (add_le_add_right h _))).op a₀) =
    A.obj.map (IntervalHom.leftIncl ℓ ε).op a₀
  rw [presheaf_map_map]; exact presheaf_map_eq_of_phase (by simp) a₀

/-- Right-shift morphism $\mathrm{Ext}_\varepsilon(A) \to A$ sending $a \in A(\ell + \varepsilon)$
to $a|_{[\varepsilon, \ell + \varepsilon]}$. -/
@[expose] def extShift (ε : ℝ≥0) (A : IntSheaf.{u}) : (extFunctor ε).obj A ⟶ A :=
  IntSheaf.homMk
    { app := fun x ↦ ↾fun a ↦ A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op a
      naturality := fun ⦃x y⦄ f ↦ by
        ext a; let a₀ : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε))) := a
        change A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op
            (A.obj.map ((addShiftFunctor ε).map f.unop).op a₀) =
          A.obj.map f (A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op a₀)
        rw [presheaf_map_map, ← Quiver.Hom.op_unop f, presheaf_map_map]
        exact presheaf_map_eq_of_phase (by simp [add_comm]) a₀ }

@[simp] lemma extShift_app_app (ε : ℝ≥0) (A : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (a : A.obj.obj (op (IntervalCat.mk (x.unop.length + ε)))) :
    (extShift ε A).hom.app x a = A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op a := by rfl

/-- The $A$-type $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$ with state sheaf
$\mathrm{Ext}_\varepsilon(A)$, input $a \mapsto a|_{[\varepsilon, \ell + \varepsilon]}$, and output
$a \mapsto a|_{[0, \ell]}$ so that the output lags the input by $\varepsilon$. -/
@[expose] def delayMachine (A : IntSheaf.{u}) (ε : ℝ≥0) : Machine A A where
  apex := (extFunctor ε).obj A
  fin := extShift ε A
  fout := (extRestr ε).app A

@[simp] lemma delayMachine_apex (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (delayMachine A ε).apex = (extFunctor ε).obj A := by rfl
@[simp] lemma delayMachine_fin (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (delayMachine A ε).fin = extShift ε A := by rfl
@[simp] lemma delayMachine_fout (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (delayMachine A ε).fout = (extRestr ε).app A := by rfl

/-- The literal unswapped $\varepsilon$-advance machine on $\mathrm{Ext}_\varepsilon(A)$ with
$f^{\mathrm{in}}(a) = a|_{[0, \ell]}$ and $f^{\mathrm{out}}(a) = a|_{[\varepsilon, \ell +
\varepsilon]}$. -/
@[expose] def naiveAdvanceMachine (A : IntSheaf.{u}) (ε : ℝ≥0) : Machine A A where
  apex := (extFunctor ε).obj A
  fin := (extRestr ε).app A
  fout := extShift ε A

@[simp] lemma naiveAdvanceMachine_apex (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (naiveAdvanceMachine A ε).apex = (extFunctor ε).obj A := by rfl
@[simp] lemma naiveAdvanceMachine_fin (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (naiveAdvanceMachine A ε).fin = (extRestr ε).app A := by rfl
@[simp] lemma naiveAdvanceMachine_fout (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (naiveAdvanceMachine A ε).fout = extShift ε A := by rfl

end ExtensionAndDelay

section Inertiality

universe u

/-- A sheaf morphism $p : C \to B$ is $\varepsilon$-inertial if it factors through
$\lambda^\varepsilon_B : \mathrm{Ext}_\varepsilon(B) \to B$. -/
def IsEpsInertialMorph (ε : ℝ≥0) {C B : IntSheaf.{u}} (p : C ⟶ B) : Prop :=
  ∃ pBar : C ⟶ (extFunctor ε).obj B, pBar ≫ (extRestr ε).app B = p

lemma isEpsInertialMorph_def (ε : ℝ≥0) {C B : IntSheaf.{u}} (p : C ⟶ B) :
    IsEpsInertialMorph ε p =
      (∃ pBar : C ⟶ (extFunctor ε).obj B, pBar ≫ (extRestr ε).app B = p) := by rfl

@[simp, grind =] lemma isEpsInertialMorph_iff (ε : ℝ≥0) {C B : IntSheaf.{u}} (p : C ⟶ B) :
    IsEpsInertialMorph ε p ↔
      ∃ pBar : C ⟶ (extFunctor ε).obj B, pBar ≫ (extRestr ε).app B = p := Iff.rfl

/-- A sheaf morphism $p : C \to B$ is inertial if it is $\varepsilon$-inertial for some
$\varepsilon > 0$. -/
def IsInertialMorph {C B : IntSheaf.{u}} (p : C ⟶ B) : Prop :=
  ∃ ε : ℝ≥0, 0 < ε ∧ IsEpsInertialMorph ε p

lemma isInertialMorph_def {C B : IntSheaf.{u}} (p : C ⟶ B) :
    IsInertialMorph p = (∃ ε : ℝ≥0, 0 < ε ∧ IsEpsInertialMorph ε p) := by rfl

@[simp, grind =] lemma isInertialMorph_iff {C B : IntSheaf.{u}} (p : C ⟶ B) :
    IsInertialMorph p ↔ ∃ ε : ℝ≥0, 0 < ε ∧ IsEpsInertialMorph ε p := Iff.rfl

/-- An $(A, B)$-machine is $\varepsilon$-inertial if its output map $f^{\mathrm{out}}$ is
$\varepsilon$-inertial. -/
def Machine.IsEpsInertial (ε : ℝ≥0) {A B : IntSheaf.{u}} (M : Machine A B) : Prop :=
  IsEpsInertialMorph ε M.fout

lemma Machine.isEpsInertial_def (ε : ℝ≥0) {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsEpsInertial ε = IsEpsInertialMorph ε M.fout := by rfl

@[simp, grind =] lemma Machine.isEpsInertial_iff (ε : ℝ≥0) {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsEpsInertial ε ↔ IsEpsInertialMorph ε M.fout := Iff.rfl

/-- An $(A, B)$-machine is inertial if its output map $f^{\mathrm{out}}$ is inertial. -/
def Machine.IsInertial {A B : IntSheaf.{u}} (M : Machine A B) : Prop := IsInertialMorph M.fout

lemma Machine.isInertial_def {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInertial = IsInertialMorph M.fout := by rfl

@[simp, grind =] lemma Machine.isInertial_iff {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInertial ↔ IsInertialMorph M.fout := Iff.rfl

/-- Monotonicity of $\varepsilon$-inertiality: if $\delta \le \varepsilon$ and $p$ is
$\varepsilon$-inertial, then $p$ is $\delta$-inertial. -/
lemma IsEpsInertialMorph.mono {δ ε : ℝ≥0} (h : δ ≤ ε) {C B : IntSheaf.{u}} {p : C ⟶ B}
    (hp : IsEpsInertialMorph ε p) : IsEpsInertialMorph δ p := by
  rw [isEpsInertialMorph_def] at hp ⊢; obtain ⟨pBar, hpBar⟩ := hp
  exact ⟨pBar ≫ (extMono h).app B, by rw [Category.assoc, extMono_app_extRestr, hpBar]⟩

/-- Precomposing an $\varepsilon$-inertial morphism with any sheaf morphism preserves
$\varepsilon$-inertiality. -/
lemma IsEpsInertialMorph.comp_left {ε : ℝ≥0} {D C B : IntSheaf.{u}} {p : C ⟶ B}
    (hp : IsEpsInertialMorph ε p) (q : D ⟶ C) : IsEpsInertialMorph ε (q ≫ p) := by
  rw [isEpsInertialMorph_def] at hp ⊢; obtain ⟨pBar, hpBar⟩ := hp
  exact ⟨q ≫ pBar, by rw [Category.assoc, hpBar]⟩

/-- Postcomposing an $\varepsilon$-inertial morphism with any sheaf morphism preserves
$\varepsilon$-inertiality. -/
lemma IsEpsInertialMorph.comp_right {ε : ℝ≥0} {C B D : IntSheaf.{u}} {p : C ⟶ B}
    (hp : IsEpsInertialMorph ε p) (r : B ⟶ D) : IsEpsInertialMorph ε (p ≫ r) := by
  rw [isEpsInertialMorph_def] at hp ⊢; obtain ⟨pBar, hpBar⟩ := hp
  exact ⟨pBar ≫ (extFunctor ε).map r,
    by rw [Category.assoc, (extRestr ε).naturality r]; simp [← Category.assoc, hpBar]⟩

/-- Monotonicity of `Machine.IsEpsInertial` in the delay bound $\varepsilon$. -/
lemma Machine.IsEpsInertial.mono {δ ε : ℝ≥0} (h : δ ≤ ε) {A B : IntSheaf.{u}} {M : Machine A B}
    (hM : M.IsEpsInertial ε) : M.IsEpsInertial δ := by
  rw [Machine.isEpsInertial_def] at hM ⊢; exact hM.mono h

/-- Every $\varepsilon$-inertial machine with $\varepsilon > 0$ is inertial. -/
lemma Machine.IsEpsInertial.isInertial {ε : ℝ≥0} (hε : 0 < ε) {A B : IntSheaf.{u}}
    {M : Machine A B} (hM : M.IsEpsInertial ε) : M.IsInertial := by
  rw [Machine.isInertial_def, isInertialMorph_def]; rw [Machine.isEpsInertial_def] at hM
  exact ⟨ε, hε, hM⟩

/-- Key section-level consequence of $\varepsilon$-inertiality: for any $\delta \le \varepsilon$,
the output $p_{\ell + \delta}(d)$ on $[0, \ell + \delta]$ depends only on the restricted state
$d|_{[0, \ell]}$. -/
lemma IsEpsInertialMorph.app_add_eq_of_le {ε : ℝ≥0} {D Y : IntSheaf.{u}} {p : D ⟶ Y}
    {pBar : D ⟶ (extFunctor ε).obj Y} (hp : pBar ≫ (extRestr ε).app Y = p)
    {ℓ δ : ℝ≥0} (hδ : δ ≤ ε) (d : D.obj.obj (op (IntervalCat.mk (ℓ + δ)))) :
    p.hom.app (op (IntervalCat.mk (ℓ + δ))) d =
      Y.obj.map (IntervalHom.mk' 0 (by simp only [zero_add, add_le_add_iff_left]; exact hδ)).op
        (pBar.hom.app (op (IntervalCat.mk ℓ)) (D.obj.map (IntervalHom.leftIncl ℓ δ).op d)) := by
  let b : Y.obj.obj (op (IntervalCat.mk ((ℓ + δ) + ε))) :=
    pBar.hom.app (op (IntervalCat.mk (ℓ + δ))) d
  let b₀ : Y.obj.obj (op (IntervalCat.mk (ℓ + ε))) :=
    pBar.hom.app (op (IntervalCat.mk ℓ)) (D.obj.map (IntervalHom.leftIncl ℓ δ).op d)
  have hfac : p.hom.app (op (IntervalCat.mk (ℓ + δ))) d =
      Y.obj.map (IntervalHom.leftIncl (ℓ + δ) ε).op b :=
    app_congr_caus hp.symm (op (IntervalCat.mk (ℓ + δ))) d
  have hnat : b₀ = Y.obj.map ((addShiftFunctor ε).map (IntervalHom.leftIncl ℓ δ)).op b :=
    ConcreteCategory.congr_hom (pBar.hom.naturality (IntervalHom.leftIncl ℓ δ).op) d
  change p.hom.app (op (IntervalCat.mk (ℓ + δ))) d =
    Y.obj.map (IntervalHom.mk' 0 (by simp only [zero_add, add_le_add_iff_left]; exact hδ)).op b₀
  rw [hfac, hnat, presheaf_map_map]
  exact presheaf_map_eq_of_phase (by simp) b

/-- If the identity morphism $\mathrm{id}_A$ is $\varepsilon$-inertial, then left-endpoint
evaluation $A(\varepsilon) \to A(0)$ is injective. -/
theorem IsEpsInertialMorph.leftEnd_injective {ε : ℝ≥0} {A : IntSheaf.{u}}
    (h : IsEpsInertialMorph ε (𝟙 A)) :
    Function.Injective (A.obj.map (IntervalHom.leftEnd ε).op) := by
  rw [isEpsInertialMorph_def] at h
  obtain ⟨pBar, hpBar⟩ := h
  intro a₁ a₂ heq
  have key : ∀ a : A.obj.obj (op (IntervalCat.mk ε)),
      castLen A.obj (zero_add ε).symm a =
        pBar.hom.app (op (IntervalCat.mk 0)) (A.obj.map (IntervalHom.leftEnd ε).op a) := by
    intro a
    let b : A.obj.obj (op (IntervalCat.mk (ε + ε))) := pBar.hom.app (op (IntervalCat.mk ε)) a
    let b₀ : A.obj.obj (op (IntervalCat.mk (0 + ε))) :=
      pBar.hom.app (op (IntervalCat.mk 0)) (A.obj.map (IntervalHom.leftEnd ε).op a)
    have h1 : a = A.obj.map (IntervalHom.leftIncl ε ε).op b :=
      app_congr_caus hpBar.symm (op (IntervalCat.mk ε)) a
    have hnat : b₀ = A.obj.map ((addShiftFunctor ε).map (IntervalHom.leftEnd ε)).op b :=
      ConcreteCategory.congr_hom (pBar.hom.naturality (IntervalHom.leftEnd ε).op) a
    change castLen A.obj (zero_add ε).symm a = b₀
    rw [hnat]
    conv_lhs => rw [h1]
    dsimp only [castLen]
    rw [presheaf_map_map]
    exact presheaf_map_eq_of_phase (by simp) b
  have hc : castLen A.obj (zero_add ε).symm a₁ = castLen A.obj (zero_add ε).symm a₂ := by
    rw [key a₁, key a₂, heq]
  calc a₁ = castLen A.obj (zero_add ε) (castLen A.obj (zero_add ε).symm a₁) :=
        (castLen_cancel _ _ _).symm
    _ = castLen A.obj (zero_add ε) (castLen A.obj (zero_add ε).symm a₂) := by rw [hc]
    _ = a₂ := castLen_cancel _ _ _

/-- The identity machine $\mathrm{id}_A$ is not inertial whenever every positive duration
$\varepsilon > 0$ admits two distinct sections agreeing at $0$. -/
theorem Machine.not_isInertial_id_of_exists_ne {A : IntSheaf.{u}}
    (hne : ∀ ε : ℝ≥0, 0 < ε →
      ∃ a₁ a₂ : A.obj.obj (op (IntervalCat.mk ε)),
        a₁ ≠ a₂ ∧
        A.obj.map (IntervalHom.leftEnd ε).op a₁ = A.obj.map (IntervalHom.leftEnd ε).op a₂) :
    ¬ (Machine.id A).IsInertial := by
  rintro ⟨ε, hε, hinert⟩
  obtain ⟨a₁, a₂, hne12, heq0⟩ := hne ε hε
  exact hne12 (IsEpsInertialMorph.leftEnd_injective hinert heq0)

end Inertiality

section TotalityAndDeterminism

universe u

/-- The universal map $h^\varepsilon : \mathrm{Ext}_\varepsilon(S) \to
\mathrm{Ext}_\varepsilon(A) \times_A S$ associated to the naturality square of
$\lambda^\varepsilon$ at $p : S \to A$. -/
@[expose] def totalPullbackMap (ε : ℝ≥0) {S A : IntSheaf.{u}} (p : S ⟶ A) :
    (extFunctor ε).obj S ⟶ IntSheaf.pullbackSheaf ((extRestr ε).app A) p :=
  IntSheaf.homMk
    { app := fun x ↦ ↾fun s ↦
        ⟨(((extFunctor ε).map p).hom.app x s, ((extRestr ε).app S).hom.app x s),
          congrArg (fun m ↦ m.hom.app x s) ((extRestr ε).naturality p)⟩
      naturality := fun ⦃x y⦄ f ↦ by
        ext s
        apply Subtype.ext
        apply _root_.Prod.ext
        · change (((extFunctor ε).obj S).obj.map f ≫ ((extFunctor ε).map p).hom.app y) s =
            (((extFunctor ε).map p).hom.app x ≫ ((extFunctor ε).obj A).obj.map f) s
          exact ConcreteCategory.congr_hom (((extFunctor ε).map p).hom.naturality f) s
        · change (((extFunctor ε).obj S).obj.map f ≫ ((extRestr ε).app S).hom.app y) s =
            (((extRestr ε).app S).hom.app x ≫ S.obj.map f) s
          exact ConcreteCategory.congr_hom (((extRestr ε).app S).hom.naturality f) s }

/-- A sheaf morphism $p : S \to A$ is total if $h^\varepsilon_0$ is surjective for every
$\varepsilon > 0$. -/
def IsTotalMorph {S A : IntSheaf.{u}} (p : S ⟶ A) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → Function.Surjective ((totalPullbackMap ε p).hom.app (op (IntervalCat.mk 0)))

/-- Untagged definitional unfolding of `IsTotalMorph`. -/
lemma isTotalMorph_def {S A : IntSheaf.{u}} (p : S ⟶ A) :
  IsTotalMorph p =
    (∀ ε : ℝ≥0, 0 < ε →
      Function.Surjective ((totalPullbackMap ε p).hom.app (op (IntervalCat.mk 0)))) := by rfl

/-- A sheaf morphism $p : S \to A$ is deterministic if $h^\varepsilon_0$ is injective for every
$\varepsilon > 0$. -/
def IsDeterministicMorph {S A : IntSheaf.{u}} (p : S ⟶ A) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → Function.Injective ((totalPullbackMap ε p).hom.app (op (IntervalCat.mk 0)))

/-- Untagged definitional unfolding of `IsDeterministicMorph`. -/
lemma isDeterministicMorph_def {S A : IntSheaf.{u}} (p : S ⟶ A) :
  IsDeterministicMorph p =
    (∀ ε : ℝ≥0, 0 < ε →
      Function.Injective ((totalPullbackMap ε p).hom.app (op (IntervalCat.mk 0)))) := by rfl

private lemma exists_ext_of_surjective_zero {S A : IntSheaf.{u}} (p : S ⟶ A) {δ : ℝ≥0}
    (hsurj : Function.Surjective ((totalPullbackMap δ p).hom.app (op (IntervalCat.mk 0))))
    (ℓ : ℝ≥0) (s : S.obj.obj (op (IntervalCat.mk ℓ)))
    (a' : A.obj.obj (op (IntervalCat.mk (ℓ + δ))))
    (ha' : A.obj.map (IntervalHom.leftIncl ℓ δ).op a' = p.hom.app (op (IntervalCat.mk ℓ)) s) :
    ∃ s' : S.obj.obj (op (IntervalCat.mk (ℓ + δ))),
      S.obj.map (IntervalHom.leftIncl ℓ δ).op s' = s ∧
      p.hom.app (op (IntervalCat.mk (ℓ + δ))) s' = a' := by
  let s₀ : S.obj.obj (op (IntervalCat.mk 0)) := S.obj.map (IntervalHom.rightEnd ℓ).op s
  let a'₀ : A.obj.obj (op (IntervalCat.mk (0 + δ))) :=
    A.obj.map (IntervalHom.mk' ℓ (by simp)).op a'
  have hcomp0 : ((extRestr δ).app A).hom.app (op (IntervalCat.mk 0)) a'₀ =
      p.hom.app (op (IntervalCat.mk 0)) s₀ := by
    change A.obj.map (IntervalHom.leftIncl 0 δ).op a'₀ = p.hom.app (op (IntervalCat.mk 0)) s₀
    dsimp only [a'₀, s₀]
    rw [presheaf_map_map]
    calc
      A.obj.map (IntervalHom.leftIncl 0 δ ≫ IntervalHom.mk' ℓ (by simp)).op a' =
        A.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op a' :=
          presheaf_map_eq_of_phase (by simp) a'
      _ = A.obj.map (IntervalHom.rightEnd ℓ).op (p.hom.app (op (IntervalCat.mk ℓ)) s) := by
          rw [← presheaf_map_map, ha']
      _ = p.hom.app (op (IntervalCat.mk 0)) (S.obj.map (IntervalHom.rightEnd ℓ).op s) :=
          (ConcreteCategory.congr_hom (p.hom.naturality (IntervalHom.rightEnd ℓ).op) s).symm
  obtain ⟨s₁, hs₁⟩ := hsurj ⟨(a'₀, s₀), hcomp0⟩
  let s₁₀ : S.obj.obj (op (IntervalCat.mk (0 + δ))) := s₁
  have hs₁_a : p.hom.app (op (IntervalCat.mk (0 + δ))) s₁₀ = a'₀ :=
    congrArg (fun z ↦ (Subtype.val z).1) hs₁
  have hs₁_s : S.obj.map (IntervalHom.leftIncl 0 δ).op s₁₀ = s₀ :=
    congrArg (fun z ↦ (Subtype.val z).2) hs₁
  have hcompatS : S.obj.Compatible s (castLen S.obj (zero_add δ) s₁₀) := by
    rw [IntPresheaf.compatible_def, map_castLen]
    exact ((presheaf_map_eq_of_phase (by simp) s₁₀).trans hs₁_s).symm
  refine ⟨S.glue hcompatS, S.glue_left hcompatS, ?_⟩
  apply A.section_ext (ℓ := ℓ) (ℓ' := δ)
  · have hnat := ConcreteCategory.congr_hom
      (p.hom.naturality (IntervalHom.leftIncl ℓ δ).op).symm (S.glue hcompatS)
    dsimp at hnat
    rw [hnat, S.glue_left hcompatS, ha']
  · have hnat := ConcreteCategory.congr_hom
      (p.hom.naturality (IntervalHom.rightIncl ℓ δ).op).symm (S.glue hcompatS)
    dsimp at hnat
    rw [hnat, S.glue_right hcompatS, hom_app_castLen, hs₁_a]
    dsimp only [a'₀, castLen]
    rw [presheaf_map_map]
    exact presheaf_map_eq_of_phase (by simp) a'

private lemma ext_unique_of_injective_zero {S A : IntSheaf.{u}} (p : S ⟶ A) {δ : ℝ≥0}
    (hinj : Function.Injective ((totalPullbackMap δ p).hom.app (op (IntervalCat.mk 0))))
    (ℓ : ℝ≥0) (s₁ s₂ : S.obj.obj (op (IntervalCat.mk (ℓ + δ))))
    (hl : S.obj.map (IntervalHom.leftIncl ℓ δ).op s₁ =
      S.obj.map (IntervalHom.leftIncl ℓ δ).op s₂)
    (hp : p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₁ =
      p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₂) :
    s₁ = s₂ := by
  apply S.section_ext (ℓ := ℓ) (ℓ' := δ) hl
  let t₁ : S.obj.obj (op (IntervalCat.mk (0 + δ))) :=
    castLen S.obj (zero_add δ).symm (S.obj.map (IntervalHom.rightIncl ℓ δ).op s₁)
  let t₂ : S.obj.obj (op (IntervalCat.mk (0 + δ))) :=
    castLen S.obj (zero_add δ).symm (S.obj.map (IntervalHom.rightIncl ℓ δ).op s₂)
  have ht_eq : t₁ = t₂ := by
    apply hinj
    apply Subtype.ext
    apply _root_.Prod.ext
    · change p.hom.app (op (IntervalCat.mk (0 + δ))) t₁ =
        p.hom.app (op (IntervalCat.mk (0 + δ))) t₂
      dsimp only [t₁, t₂]
      rw [hom_app_castLen, hom_app_castLen]
      have hnat1 := ConcreteCategory.congr_hom
        (p.hom.naturality (IntervalHom.rightIncl ℓ δ).op).symm s₁
      have hnat2 := ConcreteCategory.congr_hom
        (p.hom.naturality (IntervalHom.rightIncl ℓ δ).op).symm s₂
      dsimp at hnat1 hnat2
      rw [← hnat1, ← hnat2, hp]
    · change S.obj.map (IntervalHom.leftIncl 0 δ).op t₁ =
        S.obj.map (IntervalHom.leftIncl 0 δ).op t₂
      dsimp only [t₁, t₂]
      rw [map_castLen, map_castLen, presheaf_map_map, presheaf_map_map]
      have h1 : S.obj.map ((IntervalHom.leftIncl 0 δ ≫
            eqToHom (congrArg IntervalCat.mk (zero_add δ))) ≫
            IntervalHom.rightIncl ℓ δ).op s₁ =
          S.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op s₁ :=
        presheaf_map_eq_of_phase (by simp) s₁
      have h2 : S.obj.map ((IntervalHom.leftIncl 0 δ ≫
            eqToHom (congrArg IntervalCat.mk (zero_add δ))) ≫
            IntervalHom.rightIncl ℓ δ).op s₂ =
          S.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op s₂ :=
        presheaf_map_eq_of_phase (by simp) s₂
      have hmid : S.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op s₁ =
          S.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op s₂ := by
        rw [← presheaf_map_map, ← presheaf_map_map, hl]
      exact h1.trans (hmid.trans h2.symm)
  have hback := congrArg (castLen S.obj (zero_add δ)) ht_eq
  dsimp only [t₁, t₂] at hback
  rw [castLen_cancel, castLen_cancel] at hback
  exact hback

/-- Equivalence between `IsTotalMorph p` and arbitrary-duration extension existence. -/
theorem isTotalMorph_iff_forall_length {S A : IntSheaf.{u}} (p : S ⟶ A) :
    IsTotalMorph p ↔
      ∀ (ℓ ε : ℝ≥0) (s : S.obj.obj (op (IntervalCat.mk ℓ)))
        (a' : A.obj.obj (op (IntervalCat.mk (ℓ + ε)))),
        A.obj.map (IntervalHom.leftIncl ℓ ε).op a' = p.hom.app (op (IntervalCat.mk ℓ)) s →
        ∃ s' : S.obj.obj (op (IntervalCat.mk (ℓ + ε))),
          S.obj.map (IntervalHom.leftIncl ℓ ε).op s' = s ∧
          p.hom.app (op (IntervalCat.mk (ℓ + ε))) s' = a' := by
  rw [isTotalMorph_def]
  constructor
  · intro htot ℓ ε s a' ha'
    by_cases hε : ε = 0
    · subst hε
      refine ⟨castLen S.obj (add_zero ℓ).symm s, ?_, ?_⟩
      · rw [map_castLen]
        exact presheaf_map_eq_self_of_phase_zero (by simp) s
      · rw [hom_app_castLen, ← ha']
        dsimp only [castLen]
        rw [presheaf_map_map]
        exact presheaf_map_eq_self_of_phase_zero (by simp) a'
    · exact exists_ext_of_surjective_zero p (htot ε (pos_iff_ne_zero.mpr hε)) ℓ s a' ha'
  · intro hall ε _ ⟨⟨a', s₀⟩, hcomp⟩
    obtain ⟨s', hs'l, hs'r⟩ := hall 0 ε s₀ a' hcomp
    exact ⟨s', Subtype.ext (_root_.Prod.ext hs'r hs'l)⟩

/-- Equivalence between `IsDeterministicMorph p` and arbitrary-duration extension uniqueness. -/
theorem isDeterministicMorph_iff_forall_length {S A : IntSheaf.{u}} (p : S ⟶ A) :
    IsDeterministicMorph p ↔
      ∀ (ℓ ε : ℝ≥0) (s₁ s₂ : S.obj.obj (op (IntervalCat.mk (ℓ + ε)))),
        S.obj.map (IntervalHom.leftIncl ℓ ε).op s₁ =
          S.obj.map (IntervalHom.leftIncl ℓ ε).op s₂ →
        p.hom.app (op (IntervalCat.mk (ℓ + ε))) s₁ =
          p.hom.app (op (IntervalCat.mk (ℓ + ε))) s₂ →
        s₁ = s₂ := by
  rw [isDeterministicMorph_def]
  constructor
  · intro hdet ℓ ε s₁ s₂ hl hp
    by_cases hε : ε = 0
    · subst hε
      have h1 : castLen S.obj (add_zero ℓ) s₁ = castLen S.obj (add_zero ℓ) s₂ :=
        (presheaf_map_eq_of_phase (by simp) s₁).trans
          (hl.trans (presheaf_map_eq_of_phase (by simp) s₂))
      calc s₁ = castLen S.obj (add_zero ℓ).symm (castLen S.obj (add_zero ℓ) s₁) :=
            (castLen_cancel _ _ _).symm
        _ = castLen S.obj (add_zero ℓ).symm (castLen S.obj (add_zero ℓ) s₂) := by rw [h1]
        _ = s₂ := castLen_cancel _ _ _
    · exact ext_unique_of_injective_zero p (hdet ε (pos_iff_ne_zero.mpr hε)) ℓ s₁ s₂ hl hp
  · intro hall ε _ s₁ s₂ heq
    exact hall 0 ε s₁ s₂
      (congrArg (fun z ↦ (Subtype.val z).2) heq)
      (congrArg (fun z ↦ (Subtype.val z).1) heq)

/-- Bounded-step criterion for arbitrary-duration extension existence: for any fixed
$\varepsilon > 0$, checking extensions of step size $\delta \le \varepsilon$ suffices for all
$\delta \ge 0$ by induction on $\lceil \delta / \varepsilon \rceil$. -/
theorem isTotalMorph_iff_forall_length_le {S A : IntSheaf.{u}} (p : S ⟶ A)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsTotalMorph p ↔
      ∀ (ℓ δ : ℝ≥0), δ ≤ ε →
        ∀ (s : S.obj.obj (op (IntervalCat.mk ℓ)))
          (a' : A.obj.obj (op (IntervalCat.mk (ℓ + δ)))),
          A.obj.map (IntervalHom.leftIncl ℓ δ).op a' = p.hom.app (op (IntervalCat.mk ℓ)) s →
          ∃ s' : S.obj.obj (op (IntervalCat.mk (ℓ + δ))),
            S.obj.map (IntervalHom.leftIncl ℓ δ).op s' = s ∧
            p.hom.app (op (IntervalCat.mk (ℓ + δ))) s' = a' := by
  rw [isTotalMorph_iff_forall_length]
  refine ⟨fun hall ℓ δ _ s a' ha' ↦ hall ℓ δ s a' ha', fun hsmall ↦ ?_⟩
  have hstep : ∀ (n : ℕ) (ℓ δ : ℝ≥0), δ ≤ (n : ℝ≥0) * ε →
      ∀ (s : S.obj.obj (op (IntervalCat.mk ℓ)))
        (a' : A.obj.obj (op (IntervalCat.mk (ℓ + δ)))),
        A.obj.map (IntervalHom.leftIncl ℓ δ).op a' = p.hom.app (op (IntervalCat.mk ℓ)) s →
        ∃ s' : S.obj.obj (op (IntervalCat.mk (ℓ + δ))),
          S.obj.map (IntervalHom.leftIncl ℓ δ).op s' = s ∧
          p.hom.app (op (IntervalCat.mk (ℓ + δ))) s' = a' := by
    intro n
    induction n with
    | zero =>
      intro ℓ δ hδ s a' ha'
      have hδ0 : δ = 0 := le_antisymm (by simpa using hδ) zero_le
      subst hδ0
      exact hsmall ℓ 0 zero_le s a' ha'
    | succ n ih =>
      intro ℓ δ hδ s a' ha'
      rcases le_or_gt δ ((n : ℝ≥0) * ε) with hle | hgt
      · exact ih ℓ δ hle s a' ha'
      · let δ₁ : ℝ≥0 := (n : ℝ≥0) * ε
        let δ₂ : ℝ≥0 := δ - δ₁
        have hδ₁₂ : δ₁ + δ₂ = δ := add_tsub_cancel_of_le hgt.le
        have hδ₂_le : δ₂ ≤ ε := tsub_le_iff_left.mpr (by simpa [δ₁, add_one_mul] using hδ)
        have helen : (ℓ + δ₁) + δ₂ = ℓ + δ := by rw [add_assoc, hδ₁₂]
        let a'' : A.obj.obj (op (IntervalCat.mk ((ℓ + δ₁) + δ₂))) := castLen A.obj helen.symm a'
        let a₁ : A.obj.obj (op (IntervalCat.mk (ℓ + δ₁))) :=
          A.obj.map (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op a''
        have ha₁ : A.obj.map (IntervalHom.leftIncl ℓ δ₁).op a₁ =
            p.hom.app (op (IntervalCat.mk ℓ)) s := by
          dsimp only [a₁, a'']
          rw [presheaf_map_map, map_castLen]
          exact (presheaf_map_eq_of_phase (by simp) a').trans ha'
        obtain ⟨s₁, hs₁l, hs₁r⟩ := ih ℓ δ₁ le_rfl s a₁ ha₁
        obtain ⟨s₂, hs₂l, hs₂r⟩ := hsmall (ℓ + δ₁) δ₂ hδ₂_le s₁ a'' hs₁r.symm
        refine ⟨castLen S.obj helen s₂, ?_, ?_⟩
        · rw [map_castLen]
          calc
            S.obj.map (IntervalHom.leftIncl ℓ δ ≫
                eqToHom (congrArg IntervalCat.mk helen.symm)).op s₂ =
              S.obj.map (IntervalHom.leftIncl ℓ δ₁ ≫ IntervalHom.leftIncl (ℓ + δ₁) δ₂).op s₂ :=
                presheaf_map_eq_of_phase (by simp) s₂
            _ = S.obj.map (IntervalHom.leftIncl ℓ δ₁).op
                (S.obj.map (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op s₂) :=
                (presheaf_map_map S.obj _ _ s₂).symm
            _ = s := by rw [hs₂l, hs₁l]
        · rw [hom_app_castLen, hs₂r]
          exact castLen_cancel A.obj helen.symm a'
  intro ℓ δ s a' ha'
  have hk : δ ≤ (⌈(δ : ℝ) / (ε : ℝ)⌉₊ : ℝ≥0) * ε := by
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hε : (0 : ℝ) < ε)).mp
      (Nat.le_ceil ((δ : ℝ) / (ε : ℝ)))
  exact hstep ⌈(δ : ℝ) / (ε : ℝ)⌉₊ ℓ δ hk s a' ha'

/-- Bounded-step criterion for `IsTotalMorph`: for any fixed $\varepsilon > 0$, surjectivity of
$h^\delta_0$ for $0 < \delta \le \varepsilon$ suffices for all $\delta > 0$. -/
theorem isTotalMorph_iff_le {S A : IntSheaf.{u}} (p : S ⟶ A) {ε : ℝ≥0} (hε : 0 < ε) :
    IsTotalMorph p ↔
      ∀ δ : ℝ≥0, 0 < δ → δ ≤ ε →
        Function.Surjective ((totalPullbackMap δ p).hom.app (op (IntervalCat.mk 0))) := by
  refine ⟨fun h δ hδ _ ↦ h δ hδ, fun hsmall ↦ (isTotalMorph_iff_forall_length_le p hε).mpr ?_⟩
  intro ℓ δ hδ s a' ha'
  by_cases hδ0 : δ = 0
  · subst hδ0
    refine ⟨castLen S.obj (add_zero ℓ).symm s, ?_, ?_⟩
    · rw [map_castLen]
      exact presheaf_map_eq_self_of_phase_zero (by simp) s
    · rw [hom_app_castLen, ← ha']
      dsimp only [castLen]
      rw [presheaf_map_map]
      exact presheaf_map_eq_self_of_phase_zero (by simp) a'
  · exact exists_ext_of_surjective_zero p (hsmall δ (pos_iff_ne_zero.mpr hδ0) hδ) ℓ s a' ha'

/-- Bounded-step criterion for arbitrary-duration extension uniqueness: for any fixed
$\varepsilon > 0$, checking uniqueness for step sizes $\delta \le \varepsilon$ suffices for all
$\delta \ge 0$ by induction on $\lceil \delta / \varepsilon \rceil$. -/
theorem isDeterministicMorph_iff_forall_length_le {S A : IntSheaf.{u}} (p : S ⟶ A)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsDeterministicMorph p ↔
      ∀ (ℓ δ : ℝ≥0), δ ≤ ε →
        ∀ (s₁ s₂ : S.obj.obj (op (IntervalCat.mk (ℓ + δ)))),
          S.obj.map (IntervalHom.leftIncl ℓ δ).op s₁ =
            S.obj.map (IntervalHom.leftIncl ℓ δ).op s₂ →
          p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₁ =
            p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₂ →
          s₁ = s₂ := by
  rw [isDeterministicMorph_iff_forall_length]
  refine ⟨fun hall ℓ δ _ s₁ s₂ hl hp ↦ hall ℓ δ s₁ s₂ hl hp, fun hsmall ↦ ?_⟩
  have hstep : ∀ (n : ℕ) (ℓ δ : ℝ≥0), δ ≤ (n : ℝ≥0) * ε →
      ∀ (s₁ s₂ : S.obj.obj (op (IntervalCat.mk (ℓ + δ)))),
        S.obj.map (IntervalHom.leftIncl ℓ δ).op s₁ =
          S.obj.map (IntervalHom.leftIncl ℓ δ).op s₂ →
        p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₁ =
          p.hom.app (op (IntervalCat.mk (ℓ + δ))) s₂ →
        s₁ = s₂ := by
    intro n
    induction n with
    | zero =>
      intro ℓ δ hδ s₁ s₂ hl hp
      have hδ0 : δ = 0 := le_antisymm (by simpa using hδ) zero_le
      subst hδ0
      exact hsmall ℓ 0 zero_le s₁ s₂ hl hp
    | succ n ih =>
      intro ℓ δ hδ s₁ s₂ hl hp
      rcases le_or_gt δ ((n : ℝ≥0) * ε) with hle | hgt
      · exact ih ℓ δ hle s₁ s₂ hl hp
      · let δ₁ : ℝ≥0 := (n : ℝ≥0) * ε
        let δ₂ : ℝ≥0 := δ - δ₁
        have hδ₁₂ : δ₁ + δ₂ = δ := add_tsub_cancel_of_le hgt.le
        have hδ₂_le : δ₂ ≤ ε := tsub_le_iff_left.mpr (by simpa [δ₁, add_one_mul] using hδ)
        have helen : (ℓ + δ₁) + δ₂ = ℓ + δ := by rw [add_assoc, hδ₁₂]
        let s₁' := castLen S.obj helen.symm s₁
        let s₂' := castLen S.obj helen.symm s₂
        have hp' : p.hom.app (op (IntervalCat.mk ((ℓ + δ₁) + δ₂))) s₁' =
            p.hom.app (op (IntervalCat.mk ((ℓ + δ₁) + δ₂))) s₂' := by
          dsimp only [s₁', s₂']
          rw [hom_app_castLen, hom_app_castLen, hp]
        have hl₁ : S.obj.map (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op s₁' =
            S.obj.map (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op s₂' := by
          apply ih ℓ δ₁ le_rfl
          · rw [presheaf_map_map, presheaf_map_map]
            dsimp only [s₁', s₂']
            rw [map_castLen, map_castLen]
            exact (presheaf_map_eq_of_phase (by simp) s₁).trans
              (hl.trans (presheaf_map_eq_of_phase (by simp) s₂))
          · have hnat1 := ConcreteCategory.congr_hom
              (p.hom.naturality (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op).symm s₁'
            have hnat2 := ConcreteCategory.congr_hom
              (p.hom.naturality (IntervalHom.leftIncl (ℓ + δ₁) δ₂).op).symm s₂'
            dsimp at hnat1 hnat2
            rw [← hnat1, ← hnat2, hp']
        have hs' : s₁' = s₂' := hsmall (ℓ + δ₁) δ₂ hδ₂_le s₁' s₂' hl₁ hp'
        calc s₁ = castLen S.obj helen s₁' := (castLen_cancel _ _ _).symm
          _ = castLen S.obj helen s₂' := by rw [hs']
          _ = s₂ := castLen_cancel _ _ _
  intro ℓ δ s₁ s₂ hl hp
  have hk : δ ≤ (⌈(δ : ℝ) / (ε : ℝ)⌉₊ : ℝ≥0) * ε := by
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hε : (0 : ℝ) < ε)).mp
      (Nat.le_ceil ((δ : ℝ) / (ε : ℝ)))
  exact hstep ⌈(δ : ℝ) / (ε : ℝ)⌉₊ ℓ δ hk s₁ s₂ hl hp

/-- Bounded-step criterion for `IsDeterministicMorph`: for any fixed $\varepsilon > 0$,
injectivity of $h^\delta_0$ for $0 < \delta \le \varepsilon$ suffices for all $\delta > 0$. -/
theorem isDeterministicMorph_iff_le {S A : IntSheaf.{u}} (p : S ⟶ A) {ε : ℝ≥0} (hε : 0 < ε) :
    IsDeterministicMorph p ↔
      ∀ δ : ℝ≥0, 0 < δ → δ ≤ ε →
        Function.Injective ((totalPullbackMap δ p).hom.app (op (IntervalCat.mk 0))) := by
  refine ⟨fun h δ hδ _ ↦ h δ hδ,
    fun hsmall ↦ (isDeterministicMorph_iff_forall_length_le p hε).mpr ?_⟩
  intro ℓ δ hδ s₁ s₂ hl hp
  by_cases hδ0 : δ = 0
  · subst hδ0
    have h1 : castLen S.obj (add_zero ℓ) s₁ = castLen S.obj (add_zero ℓ) s₂ :=
      (presheaf_map_eq_of_phase (by simp) s₁).trans
        (hl.trans (presheaf_map_eq_of_phase (by simp) s₂))
    calc s₁ = castLen S.obj (add_zero ℓ).symm (castLen S.obj (add_zero ℓ) s₁) :=
          (castLen_cancel _ _ _).symm
      _ = castLen S.obj (add_zero ℓ).symm (castLen S.obj (add_zero ℓ) s₂) := by rw [h1]
      _ = s₂ := castLen_cancel _ _ _
  · exact ext_unique_of_injective_zero p (hsmall δ (pos_iff_ne_zero.mpr hδ0) hδ) ℓ s₁ s₂ hl hp

/-- Every identity morphism in `IntSheaf` is total. -/
lemma isTotalMorph_id (A : IntSheaf.{u}) : IsTotalMorph (𝟙 A) :=
  fun _ _ ⟨⟨a', _⟩, h⟩ ↦ ⟨a', Subtype.ext (_root_.Prod.ext rfl h)⟩

/-- Every identity morphism in `IntSheaf` is deterministic. -/
lemma isDeterministicMorph_id (A : IntSheaf.{u}) : IsDeterministicMorph (𝟙 A) :=
  fun _ _ _ _ h ↦ congrArg (fun z ↦ (Subtype.val z).1) h

/-- Composition of total morphisms is total. -/
lemma isTotalMorph_comp {S B A : IntSheaf.{u}} {p : S ⟶ B} {q : B ⟶ A}
    (hp : IsTotalMorph p) (hq : IsTotalMorph q) : IsTotalMorph (p ≫ q) := by
  rw [isTotalMorph_iff_forall_length] at hp hq ⊢
  intro ℓ ε s a' ha'
  obtain ⟨b', hb'l, hb'r⟩ := hq ℓ ε (p.hom.app _ s) a' ha'
  obtain ⟨s', hs'l, hs'r⟩ := hp ℓ ε s b' hb'l
  exact ⟨s', hs'l, by change q.hom.app _ (p.hom.app _ s') = a'; rw [hs'r, hb'r]⟩

/-- Composition of deterministic morphisms is deterministic. -/
lemma isDeterministicMorph_comp {S B A : IntSheaf.{u}} {p : S ⟶ B} {q : B ⟶ A}
    (hp : IsDeterministicMorph p) (hq : IsDeterministicMorph q) :
    IsDeterministicMorph (p ≫ q) := by
  rw [isDeterministicMorph_iff_forall_length] at hp hq ⊢
  intro ℓ ε s₁ s₂ hl hpq
  refine hp ℓ ε s₁ s₂ hl (hq ℓ ε (p.hom.app _ s₁) (p.hom.app _ s₂) ?_ hpq)
  have h1 := ConcreteCategory.congr_hom (p.hom.naturality (IntervalHom.leftIncl ℓ ε).op).symm s₁
  have h2 := ConcreteCategory.congr_hom (p.hom.naturality (IntervalHom.leftIncl ℓ ε).op).symm s₂
  dsimp at h1 h2
  rw [h1, h2, hl]

/-- Every isomorphism in `IntSheaf` is total. -/
lemma isTotalMorph_of_isIso {S A : IntSheaf.{u}} (p : S ⟶ A) [IsIso p] : IsTotalMorph p := by
  rw [isTotalMorph_iff_forall_length]
  intro ℓ ε s a' ha'
  refine ⟨(inv p).hom.app _ a', ?_, app_congr_caus (IsIso.inv_hom_id p) _ a'⟩
  have hnat := ConcreteCategory.congr_hom
    ((inv p).hom.naturality (IntervalHom.leftIncl ℓ ε).op).symm a'
  dsimp at hnat
  rw [hnat, ha']
  exact app_congr_caus (IsIso.hom_inv_id p) _ s

/-- Every isomorphism in `IntSheaf` is deterministic. -/
lemma isDeterministicMorph_of_isIso {S A : IntSheaf.{u}} (p : S ⟶ A) [IsIso p] :
    IsDeterministicMorph p := by
  rw [isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ _ hp
  calc s₁ = (inv p).hom.app _ (p.hom.app _ s₁) := (app_congr_caus (IsIso.hom_inv_id p) _ s₁).symm
    _ = (inv p).hom.app _ (p.hom.app _ s₂) := by rw [hp]
    _ = s₂ := app_congr_caus (IsIso.hom_inv_id p) _ s₂

/-- Pullback stability of total morphisms along arbitrary sheaf morphisms. -/
lemma isTotalMorph_pullbackSheafFst {A B C : IntSheaf.{u}} (f : A ⟶ C) {g : B ⟶ C}
    (hg : IsTotalMorph g) : IsTotalMorph (IntSheaf.pullbackSheafFst f g) := by
  rw [isTotalMorph_iff_forall_length] at hg ⊢
  intro ℓ ε p a' ha'
  let p₀ := Subtype.val p
  have ha₀ : A.obj.map (IntervalHom.leftIncl ℓ ε).op a' = p₀.1 := ha'
  have hc' : C.obj.map (IntervalHom.leftIncl ℓ ε).op (f.hom.app _ a') = g.hom.app _ p₀.2 := by
    have hnat := ConcreteCategory.congr_hom (f.hom.naturality (IntervalHom.leftIncl ℓ ε).op).symm a'
    dsimp at hnat
    rw [hnat, ha₀]
    exact p.2
  obtain ⟨b', hb'l, hb'r⟩ := hg ℓ ε p₀.2 (f.hom.app _ a') hc'
  exact ⟨⟨(a', b'), hb'r.symm⟩, Subtype.ext (_root_.Prod.ext ha₀ hb'l), rfl⟩

/-- Pullback stability of deterministic morphisms along arbitrary sheaf morphisms. -/
lemma isDeterministicMorph_pullbackSheafFst {A B C : IntSheaf.{u}} (f : A ⟶ C) {g : B ⟶ C}
    (hg : IsDeterministicMorph g) : IsDeterministicMorph (IntSheaf.pullbackSheafFst f g) := by
  rw [isDeterministicMorph_iff_forall_length] at hg ⊢
  intro ℓ ε p₁ p₂ hl ha
  have ha' : p₁.1.1 = p₂.1.1 := ha
  apply Subtype.ext
  apply _root_.Prod.ext ha'
  exact hg ℓ ε p₁.1.2 p₂.1.2 (congrArg (fun z ↦ (Subtype.val z).2) hl)
    (by rw [← p₁.2, ← p₂.2, ha'])

/-- Tensor product of total morphisms is total. -/
lemma isTotalMorph_tensorHom {S₁ A₁ S₂ A₂ : IntSheaf.{u}} {p₁ : S₁ ⟶ A₁} {p₂ : S₂ ⟶ A₂}
    (h₁ : IsTotalMorph p₁) (h₂ : IsTotalMorph p₂) : IsTotalMorph (p₁ ⊗ₘ p₂) := by
  rw [isTotalMorph_iff_forall_length] at h₁ h₂ ⊢
  intro ℓ ε s a' ha'
  obtain ⟨s₁', hs₁l, hs₁r⟩ := h₁ ℓ ε s.1 a'.1 (congrArg Prod.fst ha')
  obtain ⟨s₂', hs₂l, hs₂r⟩ := h₂ ℓ ε s.2 a'.2 (congrArg Prod.snd ha')
  exact ⟨(s₁', s₂'), _root_.Prod.ext hs₁l hs₂l, _root_.Prod.ext hs₁r hs₂r⟩

/-- Tensor product of deterministic morphisms is deterministic. -/
lemma isDeterministicMorph_tensorHom {S₁ A₁ S₂ A₂ : IntSheaf.{u}} {p₁ : S₁ ⟶ A₁} {p₂ : S₂ ⟶ A₂}
    (h₁ : IsDeterministicMorph p₁) (h₂ : IsDeterministicMorph p₂) :
    IsDeterministicMorph (p₁ ⊗ₘ p₂) := by
  rw [isDeterministicMorph_iff_forall_length] at h₁ h₂ ⊢
  intro ℓ ε s₁ s₂ hl hp
  exact _root_.Prod.ext
    (h₁ ℓ ε s₁.1 s₂.1 (congrArg Prod.fst hl) (congrArg Prod.fst hp))
    (h₂ ℓ ε s₁.2 s₂.2 (congrArg Prod.snd hl) (congrArg Prod.snd hp))

/-- Input-totality of a machine: $f^{\mathrm{in}}$ is a total sheaf morphism. -/
def Machine.IsInputTotal {A B : IntSheaf.{u}} (M : Machine A B) : Prop := IsTotalMorph M.fin

lemma Machine.isInputTotal_def {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInputTotal = IsTotalMorph M.fin := by rfl

@[simp, grind =] lemma Machine.isInputTotal_iff {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInputTotal ↔ IsTotalMorph M.fin := Iff.rfl

/-- Input-determinism of a machine: $f^{\mathrm{in}}$ is a deterministic sheaf morphism. -/
def Machine.IsInputDeterministic {A B : IntSheaf.{u}} (M : Machine A B) : Prop :=
  IsDeterministicMorph M.fin

lemma Machine.isInputDeterministic_def {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInputDeterministic = IsDeterministicMorph M.fin := by rfl

@[simp, grind =] lemma Machine.isInputDeterministic_iff {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsInputDeterministic ↔ IsDeterministicMorph M.fin := Iff.rfl

/-- Full causal totality of a machine: $f^{\mathrm{in}}$ is total and $f^{\mathrm{out}}$ is
inertial. -/
def Machine.IsTotal {A B : IntSheaf.{u}} (M : Machine A B) : Prop :=
  IsTotalMorph M.fin ∧ M.IsInertial

lemma Machine.isTotal_def {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsTotal = (IsTotalMorph M.fin ∧ M.IsInertial) := by rfl

@[simp, grind =] lemma Machine.isTotal_iff {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsTotal ↔ IsTotalMorph M.fin ∧ M.IsInertial := Iff.rfl

/-- Full causal determinism of a machine: $f^{\mathrm{in}}$ is deterministic and $f^{\mathrm{out}}$
is inertial. -/
def Machine.IsDeterministic {A B : IntSheaf.{u}} (M : Machine A B) : Prop :=
  IsDeterministicMorph M.fin ∧ M.IsInertial

lemma Machine.isDeterministic_def {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsDeterministic = (IsDeterministicMorph M.fin ∧ M.IsInertial) := by rfl

@[simp, grind =] lemma Machine.isDeterministic_iff {A B : IntSheaf.{u}} (M : Machine A B) :
    M.IsDeterministic ↔ IsDeterministicMorph M.fin ∧ M.IsInertial := Iff.rfl

/-- Identity machines are input-total. -/
lemma Machine.id_isInputTotal (A : IntSheaf.{u}) : (Machine.id A).IsInputTotal := isTotalMorph_id A

/-- Identity machines are input-deterministic. -/
lemma Machine.id_isInputDeterministic (A : IntSheaf.{u}) : (Machine.id A).IsInputDeterministic :=
  isDeterministicMorph_id A

/-- Input-totality is preserved by series composition of machines. -/
theorem Machine.comp_isTotalFin {A B C : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : IsTotalMorph M₁.fin) (h₂ : IsTotalMorph M₂.fin) :
    IsTotalMorph (M₁.comp M₂).fin :=
  isTotalMorph_comp (isTotalMorph_pullbackSheafFst M₁.fout h₂) h₁

/-- Input-determinism is preserved by series composition of machines. -/
theorem Machine.comp_isDeterministicFin {A B C : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : IsDeterministicMorph M₁.fin) (h₂ : IsDeterministicMorph M₂.fin) :
    IsDeterministicMorph (M₁.comp M₂).fin :=
  isDeterministicMorph_comp (isDeterministicMorph_pullbackSheafFst M₁.fout h₂) h₁

/-- `Machine.IsInputTotal` is closed under series composition. -/
lemma Machine.IsInputTotal.comp {A B C : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : M₁.IsInputTotal) (h₂ : M₂.IsInputTotal) : (M₁.comp M₂).IsInputTotal :=
  Machine.comp_isTotalFin h₁ h₂

/-- `Machine.IsInputDeterministic` is closed under series composition. -/
lemma Machine.IsInputDeterministic.comp {A B C : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : M₁.IsInputDeterministic) (h₂ : M₂.IsInputDeterministic) :
    (M₁.comp M₂).IsInputDeterministic :=
  Machine.comp_isDeterministicFin h₁ h₂

/-- `Machine.IsInputTotal` is closed under parallel tensor products. -/
lemma Machine.IsInputTotal.prod {A B C D : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsInputTotal) (h₂ : M₂.IsInputTotal) : (M₁.prod M₂).IsInputTotal :=
  isTotalMorph_tensorHom h₁ h₂

/-- `Machine.IsInputDeterministic` is closed under parallel tensor products. -/
lemma Machine.IsInputDeterministic.prod {A B C D : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsInputDeterministic) (h₂ : M₂.IsInputDeterministic) :
    (M₁.prod M₂).IsInputDeterministic :=
  isDeterministicMorph_tensorHom h₁ h₂

/-- `Machine.IsInputTotal` is closed under arbitrary indexed products `Machine.pi`. -/
theorem Machine.pi_isInputTotal {ι : Type u} {A B : ι → IntSheaf.{u}}
    {M : ∀ i : ι, Machine (A i) (B i)} (hM : ∀ i : ι, (M i).IsInputTotal) :
    (Machine.pi M).IsInputTotal := by
  rw [Machine.isInputTotal_def, isTotalMorph_iff_forall_length]
  intro ℓ ε p a' ha'
  choose s' hs'l hs'r using fun i : ι ↦
    (isTotalMorph_iff_forall_length (M i).fin).mp (hM i) ℓ ε (p i) (a' i) (congrFun ha' i)
  exact ⟨s', funext hs'l, funext hs'r⟩

/-- `Machine.IsInputDeterministic` is closed under arbitrary indexed products `Machine.pi`. -/
theorem Machine.pi_isInputDeterministic {ι : Type u} {A B : ι → IntSheaf.{u}}
    {M : ∀ i : ι, Machine (A i) (B i)} (hM : ∀ i : ι, (M i).IsInputDeterministic) :
    (Machine.pi M).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_def, isDeterministicMorph_iff_forall_length]
  intro ℓ ε p₁ p₂ hl hp; funext i
  exact (isDeterministicMorph_iff_forall_length (M i).fin).mp (hM i) ℓ ε (p₁ i) (p₂ i)
    (congrFun hl i) (congrFun hp i)

/-- Invariance of `Machine.IsInputTotal` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isInputTotal_iff {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsInputTotal ↔ M'.IsInputTotal := by
  rw [Machine.isInputTotal_def, Machine.isInputTotal_def]
  exact ⟨fun hM ↦ e.inv_fin_comp ▸ isTotalMorph_comp (isTotalMorph_of_isIso e.iso.inv) hM,
    fun hM' ↦ e.fin_comp ▸ isTotalMorph_comp (isTotalMorph_of_isIso e.iso.hom) hM'⟩

/-- Invariance of `Machine.IsInputDeterministic` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isInputDeterministic_iff {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsInputDeterministic ↔ M'.IsInputDeterministic := by
  rw [Machine.isInputDeterministic_def, Machine.isInputDeterministic_def]
  refine ⟨fun hM ↦ ?_, fun hM' ↦ ?_⟩
  · rw [← e.inv_fin_comp]; exact isDeterministicMorph_comp (isDeterministicMorph_of_isIso _) hM
  · rw [← e.fin_comp]; exact isDeterministicMorph_comp (isDeterministicMorph_of_isIso _) hM'

/-- Invariance of `Machine.IsEpsInertial` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isEpsInertial_iff {ε : ℝ≥0} {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsEpsInertial ε ↔ M'.IsEpsInertial ε := by
  rw [Machine.isEpsInertial_def, Machine.isEpsInertial_def]
  refine ⟨fun hM ↦ ?_, fun hM' ↦ ?_⟩
  · rw [← e.inv_fout_comp]; exact hM.comp_left e.iso.inv
  · rw [← e.fout_comp]; exact hM'.comp_left e.iso.hom

/-- Invariance of `Machine.IsInertial` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isInertial_iff {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsInertial ↔ M'.IsInertial := by
  simp only [Machine.isInertial_iff, isInertialMorph_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ e.isEpsInertial_iff

/-- Invariance of `Machine.IsTotal` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isTotal_iff {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsTotal ↔ M'.IsTotal :=
  and_congr e.isInputTotal_iff e.isInertial_iff

/-- Invariance of `Machine.IsDeterministic` under span isomorphisms `Machine.Iso`. -/
theorem Machine.Iso.isDeterministic_iff {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : M.IsDeterministic ↔ M'.IsDeterministic :=
  and_congr e.isInputDeterministic_iff e.isInertial_iff

/-- If $M_2$ is $\varepsilon$-inertial, then $M_1 \fatsemi M_2$ is $\varepsilon$-inertial. -/
theorem Machine.comp_isEpsInertial_of_right {A B C : IntSheaf.{u}}
    (M₁ : Machine A B) {M₂ : Machine B C} {ε : ℝ≥0} (h₂ : M₂.IsEpsInertial ε) :
    (M₁.comp M₂).IsEpsInertial ε := by
  rw [Machine.isEpsInertial_def, Machine.comp_fout]; exact h₂.comp_left _

/-- If $M_2$ is inertial, then $M_1 \fatsemi M_2$ is inertial. -/
theorem Machine.comp_isInertial_of_right {A B C : IntSheaf.{u}}
    (M₁ : Machine A B) {M₂ : Machine B C} (h₂ : M₂.IsInertial) :
    (M₁.comp M₂).IsInertial := by
  obtain ⟨ε, hε, h₂ε⟩ := h₂
  exact ⟨ε, hε, M₁.comp_isEpsInertial_of_right h₂ε⟩

/-- Series composition preserves `Machine.IsTotal` whenever the left factor is input-total and the
right factor is total. -/
theorem Machine.IsTotal.comp_of_isInputTotal {A B C : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine B C} (h₁ : M₁.IsInputTotal) (h₂ : M₂.IsTotal) :
    (M₁.comp M₂).IsTotal :=
  ⟨Machine.comp_isTotalFin h₁ h₂.1, M₁.comp_isInertial_of_right h₂.2⟩

/-- `Machine.IsTotal` is closed under series composition. -/
theorem Machine.IsTotal.comp {A B C : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : M₁.IsTotal) (h₂ : M₂.IsTotal) : (M₁.comp M₂).IsTotal :=
  h₂.comp_of_isInputTotal h₁.1

/-- Series composition preserves `Machine.IsDeterministic` whenever the left factor is
input-deterministic and the right factor is deterministic. -/
theorem Machine.IsDeterministic.comp_of_isInputDeterministic {A B C : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : M₁.IsInputDeterministic) (h₂ : M₂.IsDeterministic) :
    (M₁.comp M₂).IsDeterministic :=
  ⟨Machine.comp_isDeterministicFin h₁ h₂.1, M₁.comp_isInertial_of_right h₂.2⟩

/-- `Machine.IsDeterministic` is closed under series composition. -/
theorem Machine.IsDeterministic.comp {A B C : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine B C}
    (h₁ : M₁.IsDeterministic) (h₂ : M₂.IsDeterministic) : (M₁.comp M₂).IsDeterministic :=
  h₂.comp_of_isInputDeterministic h₁.1

/-- Parallel tensor product preserves $\varepsilon$-inertiality. -/
theorem Machine.prod_isEpsInertial {ε : ℝ≥0} {A B C D : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsEpsInertial ε) (h₂ : M₂.IsEpsInertial ε) :
    (M₁.prod M₂).IsEpsInertial ε := by
  rw [Machine.isEpsInertial_def] at h₁ h₂ ⊢
  rw [isEpsInertialMorph_def] at h₁ h₂ ⊢
  obtain ⟨p₁, hp₁⟩ := h₁; obtain ⟨p₂, hp₂⟩ := h₂
  refine ⟨IntSheaf.homMk
    { app := fun x ↦ ↾fun s ↦ (p₁.hom.app x s.1, p₂.hom.app x s.2)
      naturality := fun ⦃x y⦄ u ↦ by
        ext s
        apply _root_.Prod.ext
        · change (M₁.apex.obj.map u ≫ p₁.hom.app y) s.1 =
            (p₁.hom.app x ≫ ((extFunctor ε).obj B).obj.map u) s.1
          exact ConcreteCategory.congr_hom (p₁.hom.naturality u) s.1
        · change (M₂.apex.obj.map u ≫ p₂.hom.app y) s.2 =
            (p₂.hom.app x ≫ ((extFunctor ε).obj D).obj.map u) s.2
          exact ConcreteCategory.congr_hom (p₂.hom.naturality u) s.2 }, ?_⟩
  ext ℓ s
  apply _root_.Prod.ext
  · change (p₁ ≫ (extRestr ε).app B).hom.app (op (IntervalCat.mk ℓ)) s.1 =
      M₁.fout.hom.app (op (IntervalCat.mk ℓ)) s.1
    exact app_congr_caus hp₁ (op (IntervalCat.mk ℓ)) s.1
  · change (p₂ ≫ (extRestr ε).app D).hom.app (op (IntervalCat.mk ℓ)) s.2 =
      M₂.fout.hom.app (op (IntervalCat.mk ℓ)) s.2
    exact app_congr_caus hp₂ (op (IntervalCat.mk ℓ)) s.2

/-- Parallel tensor product preserves inertiality (with delay $\min(\varepsilon_1,
\varepsilon_2)$). -/
theorem Machine.prod_isInertial {A B C D : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsInertial) (h₂ : M₂.IsInertial) : (M₁.prod M₂).IsInertial := by
  obtain ⟨ε₁, hε₁, hm₁⟩ := h₁; obtain ⟨ε₂, hε₂, hm₂⟩ := h₂
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    Machine.prod_isEpsInertial (hm₁.mono (min_le_left _ _)) (hm₂.mono (min_le_right _ _))⟩

/-- `Machine.IsTotal` is closed under parallel tensor products. -/
theorem Machine.IsTotal.prod {A B C D : IntSheaf.{u}} {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsTotal) (h₂ : M₂.IsTotal) : (M₁.prod M₂).IsTotal :=
  ⟨isTotalMorph_tensorHom h₁.1 h₂.1, Machine.prod_isInertial h₁.2 h₂.2⟩

/-- `Machine.IsDeterministic` is closed under parallel tensor products. -/
theorem Machine.IsDeterministic.prod {A B C D : IntSheaf.{u}}
    {M₁ : Machine A B} {M₂ : Machine C D}
    (h₁ : M₁.IsDeterministic) (h₂ : M₂.IsDeterministic) : (M₁.prod M₂).IsDeterministic :=
  ⟨isDeterministicMorph_tensorHom h₁.1 h₂.1, Machine.prod_isInertial h₁.2 h₂.2⟩

/-- Indexed product `Machine.pi` preserves uniform $\varepsilon$-inertiality. -/
theorem Machine.pi_isEpsInertial {ε : ℝ≥0} {ι : Type u} {A B : ι → IntSheaf.{u}}
    {M : ∀ i : ι, Machine (A i) (B i)} (hM : ∀ i : ι, (M i).IsEpsInertial ε) :
    (Machine.pi M).IsEpsInertial ε := by
  choose pBar hpBar using fun i : ι ↦ (hM i : ∃ pBar : (M i).apex ⟶ (extFunctor ε).obj (B i),
    pBar ≫ (extRestr ε).app (B i) = (M i).fout)
  refine ⟨IntSheaf.homMk
    { app := fun x ↦ ↾fun s i ↦ (pBar i).hom.app x (s i)
      naturality := fun ⦃x y⦄ u ↦ by
        ext s; funext i
        change ((M i).apex.obj.map u ≫ (pBar i).hom.app y) (s i) =
          ((pBar i).hom.app x ≫ ((extFunctor ε).obj (B i)).obj.map u) (s i)
        exact ConcreteCategory.congr_hom ((pBar i).hom.naturality u) (s i) }, ?_⟩
  ext ℓ s; funext i
  change (pBar i ≫ (extRestr ε).app (B i)).hom.app (op (IntervalCat.mk ℓ)) (s i) =
    (M i).fout.hom.app (op (IntervalCat.mk ℓ)) (s i)
  exact app_congr_caus (hpBar i) (op (IntervalCat.mk ℓ)) (s i)

/-- The $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$ is $\varepsilon$-inertial. -/
theorem delayMachine_isEpsInertial (A : IntSheaf.{u}) (ε : ℝ≥0) :
    (delayMachine A ε).IsEpsInertial ε :=
  ⟨𝟙 ((extFunctor ε).obj A), Category.id_comp _⟩

/-- The $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$ is input-total. -/
theorem delayMachine_isTotalFin (A : IntSheaf.{u}) (ε : ℝ≥0) :
    IsTotalMorph (delayMachine A ε).fin := by
  rw [isTotalMorph_iff_forall_length]
  intro ℓ δ s a' ha'
  let s₀ : A.obj.obj (op (IntervalCat.mk (ℓ + ε))) := s
  have ha₀ : A.obj.map (IntervalHom.leftIncl ℓ δ).op a' =
      A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op s₀ := ha'
  have helen : (ℓ + ε) + δ = (ℓ + δ) + ε := by abel
  have hcompat : A.obj.Compatible s₀
      (A.obj.map (IntervalHom.mk' ℓ (le_refl (ℓ + δ))).op a') := by
    rw [IntPresheaf.compatible_def, presheaf_map_map]
    calc
      A.obj.map (IntervalHom.rightEnd (ℓ + ε)).op s₀ =
        A.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.mk' ε (by simp [add_comm])).op s₀ :=
          presheaf_map_eq_of_phase (by simp) s₀
      _ = A.obj.map (IntervalHom.rightEnd ℓ ≫ IntervalHom.leftIncl ℓ δ).op a' := by
          rw [← presheaf_map_map, ← presheaf_map_map, ← ha₀]
      _ = A.obj.map (IntervalHom.leftEnd δ ≫ IntervalHom.mk' ℓ (le_refl (ℓ + δ))).op a' :=
          presheaf_map_eq_of_phase (by simp) a'
  refine ⟨castLen A.obj helen (A.glue hcompat), ?_, ?_⟩
  · change A.obj.map ((addShiftFunctor ε).map (IntervalHom.leftIncl ℓ δ)).op
      (castLen A.obj helen (A.glue hcompat)) = s₀
    rw [map_castLen]
    exact (presheaf_map_eq_of_phase (by simp) (A.glue hcompat)).trans (A.glue_left hcompat)
  · change A.obj.map (IntervalHom.mk' ε (by simp [add_comm])).op
      (castLen A.obj helen (A.glue hcompat)) = a'
    apply A.section_ext (ℓ := ℓ) (ℓ' := δ)
    · rw [presheaf_map_map, map_castLen]
      calc
        A.obj.map ((IntervalHom.leftIncl ℓ δ ≫ IntervalHom.mk' ε (by simp [add_comm])) ≫
            eqToHom (congrArg IntervalCat.mk helen.symm)).op (A.glue hcompat) =
          A.obj.map (IntervalHom.mk' ε (by simp [add_comm]) ≫
            IntervalHom.leftIncl (ℓ + ε) δ).op (A.glue hcompat) :=
            presheaf_map_eq_of_phase (by simp) (A.glue hcompat)
        _ = A.obj.map (IntervalHom.leftIncl ℓ δ).op a' := by
            rw [← presheaf_map_map, A.glue_left hcompat, ← ha₀]
    · rw [presheaf_map_map, map_castLen]
      exact (presheaf_map_eq_of_phase (by simp [add_comm])
        (A.glue hcompat)).trans (A.glue_right hcompat)

/-- The $\varepsilon$-delay machine $\mathrm{Del}^A_\varepsilon$ is input-deterministic. -/
theorem delayMachine_isDeterministicFin (A : IntSheaf.{u}) (ε : ℝ≥0) :
    IsDeterministicMorph (delayMachine A ε).fin := by
  rw [isDeterministicMorph_iff_forall_length]
  intro ℓ δ s₁ s₂ hl hr
  let s₁₀ : A.obj.obj (op (IntervalCat.mk ((ℓ + δ) + ε))) := s₁
  let s₂₀ : A.obj.obj (op (IntervalCat.mk ((ℓ + δ) + ε))) := s₂
  have helen : (ℓ + ε) + δ = (ℓ + δ) + ε := by abel
  have h1 : castLen A.obj helen.symm s₁₀ = castLen A.obj helen.symm s₂₀ := by
    apply A.section_ext (ℓ := ℓ + ε) (ℓ' := δ)
    · rw [map_castLen, map_castLen]
      exact (presheaf_map_eq_of_phase (by simp) s₁₀).trans
        (hl.trans (presheaf_map_eq_of_phase (by simp) s₂₀))
    · rw [map_castLen, map_castLen]
      calc
        A.obj.map (IntervalHom.rightIncl (ℓ + ε) δ ≫
            eqToHom (congrArg IntervalCat.mk helen)).op s₁₀ =
          A.obj.map (IntervalHom.rightIncl ℓ δ ≫
            IntervalHom.mk' ε (by simp [add_comm])).op s₁₀ :=
            presheaf_map_eq_of_phase (by simp [add_comm]) s₁₀
        _ = A.obj.map (IntervalHom.rightIncl ℓ δ ≫
            IntervalHom.mk' ε (by simp [add_comm])).op s₂₀ := by
            rw [← presheaf_map_map, ← presheaf_map_map]
            exact congrArg (A.obj.map (IntervalHom.rightIncl ℓ δ).op) hr
        _ = A.obj.map (IntervalHom.rightIncl (ℓ + ε) δ ≫
            eqToHom (congrArg IntervalCat.mk helen)).op s₂₀ :=
            presheaf_map_eq_of_phase (by simp [add_comm]) s₂₀
  calc s₁₀ = castLen A.obj helen (castLen A.obj helen.symm s₁₀) :=
        (castLen_cancel A.obj helen.symm s₁₀).symm
    _ = castLen A.obj helen (castLen A.obj helen.symm s₂₀) := by rw [h1]
    _ = s₂₀ := castLen_cancel A.obj helen.symm s₂₀

/-- For $\varepsilon > 0$, $\mathrm{Del}^A_\varepsilon$ is a total machine. -/
theorem delayMachine_isTotal (A : IntSheaf.{u}) {ε : ℝ≥0} (hε : 0 < ε) :
    (delayMachine A ε).IsTotal :=
  ⟨delayMachine_isTotalFin A ε, ⟨ε, hε, delayMachine_isEpsInertial A ε⟩⟩

/-- For $\varepsilon > 0$, $\mathrm{Del}^A_\varepsilon$ is a deterministic machine. -/
theorem delayMachine_isDeterministic (A : IntSheaf.{u}) {ε : ℝ≥0} (hε : 0 < ε) :
    (delayMachine A ε).IsDeterministic :=
  ⟨delayMachine_isDeterministicFin A ε, ⟨ε, hε, delayMachine_isEpsInertial A ε⟩⟩

/-- Composing any $(A, B)$-machine with $\mathrm{Del}^B_\varepsilon$ produces an
$\varepsilon$-inertial machine. -/
theorem Machine.comp_delayMachine_isEpsInertial {A B : IntSheaf.{u}}
    (M : Machine A B) (ε : ℝ≥0) :
    (M.comp (delayMachine B ε)).IsEpsInertial ε :=
  ⟨IntSheaf.pullbackSheafSnd M.fout (extShift ε B), rfl⟩

/-- Composing any input-total machine with $\mathrm{Del}^B_\varepsilon$ ($\varepsilon > 0$)
produces a total machine. -/
theorem Machine.comp_delayMachine_isTotal {A B : IntSheaf.{u}} {M : Machine A B}
    (hM : M.IsInputTotal) {ε : ℝ≥0} (hε : 0 < ε) :
    (M.comp (delayMachine B ε)).IsTotal :=
  (delayMachine_isTotal B hε).comp_of_isInputTotal hM

/-- Composing any input-deterministic machine with $\mathrm{Del}^B_\varepsilon$ ($\varepsilon > 0$)
produces a deterministic machine. -/
theorem Machine.comp_delayMachine_isDeterministic {A B : IntSheaf.{u}} {M : Machine A B}
    (hM : M.IsInputDeterministic) {ε : ℝ≥0} (hε : 0 < ε) :
    (M.comp (delayMachine B ε)).IsDeterministic :=
  (delayMachine_isDeterministic B hε).comp_of_isInputDeterministic hM

end TotalityAndDeterminism

section CausalTraceTheorem

universe u

/-- Causal Trace Theorem ($\varepsilon$-inertiality): the feedback trace of any
$\varepsilon$-inertial $(A \otimes C, B \otimes C)$-machine is $\varepsilon$-inertial. -/
theorem Machine.trace_isEpsInertial {A B C : IntSheaf.{u}} {M : Machine (A ⊗ C) (B ⊗ C)}
    {ε : ℝ≥0} (hinert : M.IsEpsInertial ε) :
    M.trace.IsEpsInertial ε := by
  rw [Machine.isEpsInertial_def, Machine.trace_fout]
  exact (hinert.comp_left _).comp_right (fst B C)

/-- Causal Trace Theorem (input-totality): if $M : \mathrm{Machine}\,(A \otimes C)\,(B \otimes C)$
has total $f^{\mathrm{in}}$ and is $\varepsilon$-inertial for $\varepsilon > 0$, then the feedback
trace `M.trace` has total $f^{\mathrm{in}}_{\mathrm{tr}}$. -/
theorem Machine.trace_isTotalFin {A B C : IntSheaf.{u}} {M : Machine (A ⊗ C) (B ⊗ C)}
    (htot : IsTotalMorph M.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : M.IsEpsInertial ε) :
    IsTotalMorph M.trace.fin := by
  rw [Machine.isEpsInertial_def, isEpsInertialMorph_def] at hinert
  obtain ⟨pBar, hpBar⟩ := hinert
  rw [isTotalMorph_iff_forall_length_le M.trace.fin hε]
  intro ℓ δ hδ d a' ha'
  let d₀ : M.apex.obj.obj (op (IntervalCat.mk ℓ)) := Subtype.val d
  let b₀ : (B ⊗ C).obj.obj (op (IntervalCat.mk (ℓ + ε))) :=
    pBar.hom.app (op (IntervalCat.mk ℓ)) d₀
  let y' : B.obj.obj (op (IntervalCat.mk (ℓ + δ))) × C.obj.obj (op (IntervalCat.mk (ℓ + δ))) :=
    (B ⊗ C).obj.map
      (IntervalHom.mk' 0 (by simp only [zero_add, add_le_add_iff_left]; exact hδ)).op b₀
  have hy'_restr : (B ⊗ C).obj.map (IntervalHom.leftIncl ℓ δ).op y' =
      M.fout.hom.app (op (IntervalCat.mk ℓ)) d₀ := by
    change (B ⊗ C).obj.map (IntervalHom.leftIncl ℓ δ).op
        ((B ⊗ C).obj.map
          (IntervalHom.mk' 0 (by simp only [zero_add, add_le_add_iff_left]; exact hδ)).op b₀) =
      M.fout.hom.app (op (IntervalCat.mk ℓ)) d₀
    rw [presheaf_map_map]
    have hph : (B ⊗ C).obj.map
        (IntervalHom.leftIncl ℓ δ ≫
          IntervalHom.mk' 0 (by simp only [zero_add, add_le_add_iff_left]; exact hδ)).op b₀ =
        ((extRestr ε).app (B ⊗ C)).hom.app (op (IntervalCat.mk ℓ)) b₀ :=
      presheaf_map_eq_of_phase (by simp) b₀
    exact hph.trans (app_congr_caus hpBar (op (IntervalCat.mk ℓ)) d₀)
  have hc' : C.obj.map (IntervalHom.leftIncl ℓ δ).op y'.2 =
      (M.fin.hom.app (op (IntervalCat.mk ℓ)) d₀).2 :=
    (congrArg Prod.snd hy'_restr).trans d.2.symm
  obtain ⟨d', hd'l, hd'r⟩ :=
    (isTotalMorph_iff_forall_length M.fin).mp htot ℓ δ d₀ (a', y'.2) (_root_.Prod.ext ha' hc')
  have hd'_out : M.fout.hom.app (op (IntervalCat.mk (ℓ + δ))) d' = y' := by
    rw [IsEpsInertialMorph.app_add_eq_of_le hpBar hδ d', hd'l]
  have hd'_eq : (M.fin ≫ snd A C).hom.app (op (IntervalCat.mk (ℓ + δ))) d' =
      (M.fout ≫ snd B C).hom.app (op (IntervalCat.mk (ℓ + δ))) d' := by
    change (M.fin.hom.app _ d').2 = (M.fout.hom.app _ d').2
    rw [hd'r, hd'_out]
  refine ⟨⟨d', hd'_eq⟩, Subtype.ext hd'l, ?_⟩
  change (M.fin.hom.app _ d').1 = a'
  rw [hd'r]

/-- Causal Trace Theorem (input-determinism): if
$M : \mathrm{Machine}\,(A \otimes C)\,(B \otimes C)$ has deterministic $f^{\mathrm{in}}$ and is
$\varepsilon$-inertial for $\varepsilon > 0$, then the feedback trace `M.trace` has deterministic
$f^{\mathrm{in}}_{\mathrm{tr}}$. -/
theorem Machine.trace_isDeterministicFin {A B C : IntSheaf.{u}} {M : Machine (A ⊗ C) (B ⊗ C)}
    (hdet : IsDeterministicMorph M.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : M.IsEpsInertial ε) :
    IsDeterministicMorph M.trace.fin := by
  rw [Machine.isEpsInertial_def, isEpsInertialMorph_def] at hinert
  obtain ⟨pBar, hpBar⟩ := hinert
  rw [isDeterministicMorph_iff_forall_length_le M.trace.fin hε]
  intro ℓ δ hδ d₁ d₂ hl ha
  apply Subtype.ext
  have hl' : M.apex.obj.map (IntervalHom.leftIncl ℓ δ).op d₁.1 =
      M.apex.obj.map (IntervalHom.leftIncl ℓ δ).op d₂.1 := congrArg Subtype.val hl
  have hout : M.fout.hom.app (op (IntervalCat.mk (ℓ + δ))) d₁.1 =
      M.fout.hom.app (op (IntervalCat.mk (ℓ + δ))) d₂.1 := by
    rw [IsEpsInertialMorph.app_add_eq_of_le hpBar hδ d₁.1,
      IsEpsInertialMorph.app_add_eq_of_le hpBar hδ d₂.1, hl']
  have hc : (M.fin.hom.app (op (IntervalCat.mk (ℓ + δ))) d₁.1).2 =
      (M.fin.hom.app (op (IntervalCat.mk (ℓ + δ))) d₂.1).2 := by
    have hd1 : (M.fin.hom.app _ d₁.1).2 = (M.fout.hom.app _ d₁.1).2 := d₁.2
    have hd2 : (M.fin.hom.app _ d₂.1).2 = (M.fout.hom.app _ d₂.1).2 := d₂.2
    rw [hd1, hd2, hout]
  exact (isDeterministicMorph_iff_forall_length M.fin).mp hdet ℓ δ d₁.1 d₂.1 hl'
    (_root_.Prod.ext ha hc)

/-- Feedback trace preserves `Machine.IsTotal`. -/
theorem Machine.IsTotal.trace {A B C : IntSheaf.{u}} {M : Machine (A ⊗ C) (B ⊗ C)}
    (h : M.IsTotal) : M.trace.IsTotal := by
  obtain ⟨htot, ε, hε, hinert⟩ := h
  exact ⟨Machine.trace_isTotalFin htot hε hinert, ⟨ε, hε, Machine.trace_isEpsInertial hinert⟩⟩

/-- Feedback trace preserves `Machine.IsDeterministic`. -/
theorem Machine.IsDeterministic.trace {A B C : IntSheaf.{u}} {M : Machine (A ⊗ C) (B ⊗ C)}
    (h : M.IsDeterministic) : M.trace.IsDeterministic := by
  obtain ⟨hdet, ε, hε, hinert⟩ := h
  exact ⟨Machine.trace_isDeterministicFin hdet hε hinert,
    ⟨ε, hε, Machine.trace_isEpsInertial hinert⟩⟩

/-- Left-unitor conjugation `M.unitLeft` preserves input-totality. -/
lemma Machine.unitLeft_isTotalFin {C : IntSheaf.{u}} {M : Machine C C}
    (htot : IsTotalMorph M.fin) : IsTotalMorph M.unitLeft.fin :=
  isTotalMorph_comp htot (isTotalMorph_of_isIso (λ_ C).inv)

/-- Left-unitor conjugation `M.unitLeft` preserves input-determinism. -/
lemma Machine.unitLeft_isDeterministicFin {C : IntSheaf.{u}} {M : Machine C C}
    (hdet : IsDeterministicMorph M.fin) : IsDeterministicMorph M.unitLeft.fin :=
  isDeterministicMorph_comp hdet (isDeterministicMorph_of_isIso (λ_ C).inv)

/-- Left-unitor conjugation `M.unitLeft` preserves $\varepsilon$-inertiality. -/
lemma Machine.unitLeft_isEpsInertial {C : IntSheaf.{u}} {M : Machine C C} {ε : ℝ≥0}
    (hinert : M.IsEpsInertial ε) : M.unitLeft.IsEpsInertial ε := by
  rw [Machine.isEpsInertial_def, Machine.unitLeft_fout]
  exact hinert.comp_right (λ_ C).inv

/-- Closed-loop trace `M.loopTrace` has total terminal projection whenever $M$ is input-total and
$\varepsilon$-inertial ($\varepsilon > 0$). -/
theorem Machine.loopTrace_isTotalFin {C : IntSheaf.{u}} {M : Machine C C}
    (htot : IsTotalMorph M.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : M.IsEpsInertial ε) :
    IsTotalMorph M.loopTrace.fin :=
  (M.loopTraceIsoTrace.isInputTotal_iff).mpr
    (Machine.trace_isTotalFin (Machine.unitLeft_isTotalFin htot) hε
      (Machine.unitLeft_isEpsInertial hinert))

/-- Closed-loop trace `M.loopTrace` has deterministic terminal projection whenever $M$ is
input-deterministic and $\varepsilon$-inertial ($\varepsilon > 0$). -/
theorem Machine.loopTrace_isDeterministicFin {C : IntSheaf.{u}} {M : Machine C C}
    (hdet : IsDeterministicMorph M.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : M.IsEpsInertial ε) :
    IsDeterministicMorph M.loopTrace.fin :=
  (M.loopTraceIsoTrace.isInputDeterministic_iff).mpr
    (Machine.trace_isDeterministicFin (Machine.unitLeft_isDeterministicFin hdet) hε
      (Machine.unitLeft_isEpsInertial hinert))

/-- Closed-loop Causal Trace Theorem: if $M : \mathrm{Machine}\,C\,C$ has total and deterministic
$f^{\mathrm{in}}$ and is $\varepsilon$-inertial with $\varepsilon > 0$, then every initial
fixed-point state $d_0 \in \mathrm{Tr}^C(M)(0)$ extends to a unique closed-loop trajectory
$d \in \mathrm{Tr}^C(M)(\ell)$ on every duration $\ell \ge 0$. -/
theorem Machine.loopTrace_existsUnique_section {C : IntSheaf.{u}} {M : Machine C C}
    (htot : IsTotalMorph M.fin) (hdet : IsDeterministicMorph M.fin)
    {ε : ℝ≥0} (hε : 0 < ε) (hinert : M.IsEpsInertial ε)
    (d₀ : M.loopTrace.apex.obj.obj (op (IntervalCat.mk 0))) (ℓ : ℝ≥0) :
    ∃! d : M.loopTrace.apex.obj.obj (op (IntervalCat.mk ℓ)),
      M.loopTrace.apex.obj.map (IntervalHom.leftEnd ℓ).op d = d₀ := by
  have htotL := Machine.loopTrace_isTotalFin htot hε hinert
  have hdetL := Machine.loopTrace_isDeterministicFin hdet hε hinert
  obtain ⟨d', hd'0, _⟩ :=
    (isTotalMorph_iff_forall_length M.loopTrace.fin).mp htotL 0 ℓ d₀ PUnit.unit rfl
  refine ⟨castLen M.loopTrace.apex.obj (zero_add ℓ) d',
    by dsimp only; rw [map_castLen]; exact (presheaf_map_eq_of_phase (by simp) d').trans hd'0,
    fun d₂ hd₂ ↦ ?_⟩
  have heq : castLen M.loopTrace.apex.obj (zero_add ℓ).symm d₂ = d' := by
    refine (isDeterministicMorph_iff_forall_length M.loopTrace.fin).mp hdetL 0 ℓ
      (castLen M.loopTrace.apex.obj (zero_add ℓ).symm d₂) d' ?_
      (by cases (M.loopTrace.fin.hom.app _ _); cases (M.loopTrace.fin.hom.app _ d'); rfl)
    rw [map_castLen]; exact (presheaf_map_eq_of_phase (by simp) d₂).trans (hd₂.trans hd'0.symm)
  calc d₂ = castLen M.loopTrace.apex.obj (zero_add ℓ)
        (castLen M.loopTrace.apex.obj (zero_add ℓ).symm d₂) := (castLen_cancel _ _ _).symm
    _ = castLen M.loopTrace.apex.obj (zero_add ℓ) d' := by rw [heq]
end CausalTraceTheorem
end Papers.arxiv_2005_04715
