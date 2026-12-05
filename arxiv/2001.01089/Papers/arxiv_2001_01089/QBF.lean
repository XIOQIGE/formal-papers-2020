module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.QBF
public import Papers.arxiv_2001_01089.ELP
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Application: 3-QBF Solving via Epistemic Logic Programs

This module formalizes Section 4 of Bichler, Morak, and Woltran (`arXiv:2001.01089`), reusing
`Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.QBF` from `CslibFrontier.Logics.Propositional`:

* 3,∃-QBFs in CNF form (`QBF3`, Definition 10 / `\label{def:qbf}`) and restricted QBFs
  (`QBF3.IsRestricted`, Definition 11), bridged directly to `Cslib.Logic.PL.QBF.eval`.
* Proposition 12 (`\label{prop:sheneiter}`, Shen and Eiter 2016): the reduction `shenEiterELP` from
  3-QBFs to ELP consistency (`shenEiterELP_isConsistent_iff`, `proposition_sheneiter`), holding
  unconditionally for all well-formed `QBF3` formulas (strictly generalizing the restricted case).
* The extension `Θ↑` (`QBF3.extend`, Definition 13) adding fresh universally quantified clause
  variables `v_1, ..., v_k`.
* Proposition 14 (`QBF3.extend_isRestricted`): `Θ↑` is always a restricted QBF.
* Proposition 15 (`\label{prop:validityequivalence}`, `QBF3.extend_isValid_iff`): `Θ` and `Θ↑` are
  validity-equivalent.
* Theorem 16 (`theorem_qbf_to_elp`): for any well-formed 3-QBF `Θ`, `Θ` is valid iff
  `shenEiterELP Θ↑` is consistent.

## Main definitions

* `QBF3`, `QBF3.WellFormed`, `QBF3.toQBF`, `QBF3.IsValid`, `QBF3.IsRestricted`.
* `ShenEiterAtom`, `shenEiterELP`: the Shen–Eiter ELP encoding of a 3-QBF.
* `QBF3.extend`: the restricted extension `Θ↑`.

## Main results

* `QBF3.isValid_iff_toQBF_eval`: equivalence of `QBF3.IsValid` with `Cslib.Logic.PL.QBF.eval`.
* `shenEiterELP_isConsistent_iff`, `proposition_sheneiter`: Proposition 12 (generalized).
* `QBF3.extend_isRestricted`: Proposition 14.
* `QBF3.extend_isValid_iff`: Proposition 15.
* `theorem_qbf_to_elp`: Theorem 16.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

/-! ### 3,∃-QBFs in CNF Form and Restricted QBFs (Definitions 10 and 11) -/

/-- Definition 10 (`\label{def:qbf}`, lines 1228–1236): a `3,∃`-QBF in CNF form `∃ X ∀ Y ∃ Z φ`
over variable type `V`, where `φ` is a `Cslib.Logic.PL.CNF V`. -/
@[ext]
structure QBF3 (V : Type u) where
  /-- Outer existentially quantified variables `X`. -/
  varsX : List V
  /-- Universally quantified variables `Y`. -/
  varsY : List V
  /-- Inner existentially quantified variables `Z`. -/
  varsZ : List V
  /-- Propositional CNF matrix `φ`. -/
  matrix : CNF V
  deriving DecidableEq

namespace QBF3

variable {V : Type u}

/-- Well-formedness of a `3,∃`-QBF: `X`, `Y`, `Z` are lists of distinct, pairwise disjoint
variables covering all variables of the CNF matrix `φ`. -/
structure WellFormed (Θ : QBF3 V) : Prop where
  /-- `X` contains no duplicates. -/
  nodupX : Θ.varsX.Nodup
  /-- `Y` contains no duplicates. -/
  nodupY : Θ.varsY.Nodup
  /-- `Z` contains no duplicates. -/
  nodupZ : Θ.varsZ.Nodup
  /-- `X` and `Y` are disjoint. -/
  disjXY : List.Disjoint Θ.varsX Θ.varsY
  /-- `X` and `Z` are disjoint. -/
  disjXZ : List.Disjoint Θ.varsX Θ.varsZ
  /-- `Y` and `Z` are disjoint. -/
  disjYZ : List.Disjoint Θ.varsY Θ.varsZ
  /-- Every variable occurring in `φ` lies in `X ∪ Y ∪ Z`. -/
  vars_subset : ∀ v ∈ Θ.matrix.vars, v ∈ Θ.varsX ∨ v ∈ Θ.varsY ∨ v ∈ Θ.varsZ

/-- Embed a `QBF3` into `Cslib.Logic.PL.QBF V` as `∃ X ∀ Y ∃ Z (ofCNF φ)`. -/
def toQBF (Θ : QBF3 V) : QBF V :=
  QBF.exs Θ.varsX (QBF.alls Θ.varsY (QBF.exs Θ.varsZ (QBF.ofCNF Θ.matrix)))

/-- Validity (satisfiability) of `Θ = ∃ X ∀ Y ∃ Z φ`: there exists an `X`-assignment such that
for every `Y`-assignment agreeing on `X`, there exists a `Z`-assignment agreeing on `X ∪ Y`
satisfying `φ`. -/
def IsValid (Θ : QBF3 V) : Prop :=
  ∃ σX : V → Bool,
    ∀ σY : V → Bool, (∀ x ∈ Θ.varsX, σY x = σX x) →
      ∃ σZ : V → Bool,
        (∀ x ∈ Θ.varsX, σZ x = σX x) ∧
        (∀ y ∈ Θ.varsY, σZ y = σY y) ∧
        Θ.matrix.eval σZ = true

/-- Characterization of `QBF3.IsValid`. -/
theorem isValid_iff (Θ : QBF3 V) :
    Θ.IsValid ↔
      ∃ σX : V → Bool,
        ∀ σY : V → Bool, (∀ x ∈ Θ.varsX, σY x = σX x) →
          ∃ σZ : V → Bool,
            (∀ x ∈ Θ.varsX, σZ x = σX x) ∧
            (∀ y ∈ Θ.varsY, σZ y = σY y) ∧
            Θ.matrix.eval σZ = true :=
  Iff.rfl

/-- Bridge theorem: for any well-formed `Θ : QBF3 V`, `Θ.IsValid` coincides with evaluation of
`Θ.toQBF` in `Cslib.Logic.PL.QBF`. -/
theorem isValid_iff_toQBF_eval [DecidableEq V] (Θ : QBF3 V) (hΘ : Θ.WellFormed)
    (σ₀ : V → Bool) :
    Θ.IsValid ↔ Θ.toQBF.eval σ₀ = true := by
  simp only [toQBF, QBF.eval_exs_eq_true_iff, QBF.eval_alls_eq_true_iff, QBF.eval_ofCNF]
  constructor
  · rintro ⟨σX, hX⟩
    refine ⟨fun v ↦ if v ∈ Θ.varsX then σX v else σ₀ v, fun v hv ↦ by simp [hv], ?_⟩
    intro τY hτY
    have hagreeX : ∀ x ∈ Θ.varsX, τY x = σX x := by
      intro x hx
      have hnotinY : x ∉ Θ.varsY := hΘ.disjXY hx
      rw [hτY x hnotinY]
      simp [hx]
    obtain ⟨σZ, hZX, hZY, heval⟩ := hX τY hagreeX
    refine ⟨fun v ↦ if v ∈ Θ.varsZ then σZ v else τY v, fun v hv ↦ by simp [hv], ?_⟩
    rw [← heval]
    apply CNF.eval_congr
    intro v hv
    rcases hΘ.vars_subset v hv with hvX | hvY | hvZ
    · have hnotinZ : v ∉ Θ.varsZ := hΘ.disjXZ hvX
      simp [hnotinZ, hagreeX v hvX, hZX v hvX]
    · have hnotinZ : v ∉ Θ.varsZ := hΘ.disjYZ hvY
      simp [hnotinZ, hZY v hvY]
    · simp [hvZ]
  · rintro ⟨τX, _, hY⟩
    refine ⟨τX, fun σY hσYX ↦ ?_⟩
    let τY : V → Bool := fun v ↦ if v ∈ Θ.varsY then σY v else τX v
    have hτY : ∀ v ∉ Θ.varsY, τY v = τX v := fun v hv ↦ by simp [τY, hv]
    obtain ⟨τZ, hτZ, heval⟩ := hY τY hτY
    refine ⟨fun v ↦ if v ∈ Θ.varsZ then τZ v else σY v, ?_, ?_, ?_⟩
    · intro x hx
      have hnotinZ : x ∉ Θ.varsZ := hΘ.disjXZ hx
      simp [hnotinZ, hσYX x hx]
    · intro y hy
      have hnotinZ : y ∉ Θ.varsZ := hΘ.disjYZ hy
      simp [hnotinZ]
    · rw [← heval]
      apply CNF.eval_congr
      intro v hv
      rcases hΘ.vars_subset v hv with hvX | hvY | hvZ
      · have hnotinZ : v ∉ Θ.varsZ := hΘ.disjXZ hvX
        have hnotinY : v ∉ Θ.varsY := hΘ.disjXY hvX
        simp [hnotinZ, hτZ v hnotinZ, τY, hnotinY, hσYX v hvX]
      · have hnotinZ : v ∉ Θ.varsZ := hΘ.disjYZ hvY
        simp [hnotinZ, hτZ v hnotinZ, τY, hvY]
      · simp [hvZ]

/-- Definition 11 (lines 1245–1248): a `QBF3` is *restricted* iff `φ[y/⊤ | y ∈ Y]` is a
tautology, i.e., every assignment mapping all `y ∈ Y` to `true` satisfies `φ`. -/
def IsRestricted (Θ : QBF3 V) : Prop :=
  ∀ σ : V → Bool, (∀ y ∈ Θ.varsY, σ y = true) → Θ.matrix.eval σ = true

/-- Characterization of `QBF3.IsRestricted`. -/
theorem isRestricted_iff (Θ : QBF3 V) :
    Θ.IsRestricted ↔ ∀ σ : V → Bool, (∀ y ∈ Θ.varsY, σ y = true) → Θ.matrix.eval σ = true :=
  Iff.rfl

/-! ### Extension `Θ↑` (Definition 13, Propositions 14 and 15) -/

/-- Definition 13 (lines 1307–1314): the extension `Θ↑` introduces one fresh universally quantified
variable `v_i` per clause `C_i` and replaces each `C_i` by `v_i ∨ C_i`. -/
def extend (Θ : QBF3 V) : QBF3 (V ⊕ Fin Θ.matrix.length) where
  varsX := Θ.varsX.map Sum.inl
  varsY := Θ.varsY.map Sum.inl ++ (List.finRange Θ.matrix.length).map Sum.inr
  varsZ := Θ.varsZ.map Sum.inl
  matrix := (List.finRange Θ.matrix.length).map fun i ↦
    (Sum.inr i, true) :: (Θ.matrix[i]).relabel Sum.inl

/-- The extension `Θ↑` preserves well-formedness. -/
theorem extend_wellFormed {Θ : QBF3 V} (hΘ : Θ.WellFormed) : Θ.extend.WellFormed where
  nodupX := hΘ.nodupX.map Sum.inl_injective
  nodupY := by
    rw [extend, List.nodup_append]
    refine ⟨hΘ.nodupY.map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab
  nodupZ := hΘ.nodupZ.map Sum.inl_injective
  disjXY := by
    intro a haX haY
    simp only [extend, List.mem_map, List.mem_append] at haX haY
    rcases haX with ⟨x, hx, rfl⟩
    rcases haY with ⟨y, hy, hyEq⟩ | ⟨_, _, hcontra⟩
    · cases hyEq; exact hΘ.disjXY hx hy
    · cases hcontra
  disjXZ := by
    intro a haX haZ
    simp only [extend, List.mem_map] at haX haZ
    rcases haX with ⟨x, hx, rfl⟩
    rcases haZ with ⟨z, hz, hzEq⟩
    cases hzEq; exact hΘ.disjXZ hx hz
  disjYZ := by
    intro a haY haZ
    simp only [extend, List.mem_map, List.mem_append] at haY haZ
    rcases haZ with ⟨z, hz, rfl⟩
    rcases haY with ⟨y, hy, hyEq⟩ | ⟨_, _, hcontra⟩
    · cases hyEq; exact hΘ.disjYZ hy hz
    · cases hcontra
  vars_subset := by
    intro v hv
    rw [CNF.mem_vars] at hv
    rcases hv with ⟨c, hc, b, hmem⟩
    simp only [extend, List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    rcases List.mem_cons.1 hmem with hhead | htail
    · cases hhead
      right; left
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
    · simp only [Clause.relabel, List.mem_map] at htail
      rcases htail with ⟨⟨w, pol⟩, hw, hEq⟩
      cases hEq
      have hwVars : w ∈ Θ.matrix.vars :=
        CNF.mem_vars.2 ⟨Θ.matrix[i], List.getElem_mem .., pol, hw⟩
      rcases hΘ.vars_subset w hwVars with hwX | hwY | hwZ
      · left; exact List.mem_map.2 ⟨w, hwX, rfl⟩
      · right; left; exact List.mem_append_left _ (List.mem_map.2 ⟨w, hwY, rfl⟩)
      · right; right; exact List.mem_map.2 ⟨w, hwZ, rfl⟩

/-- Proposition 14 (lines 1319–1321): for any `QBF3` `Θ`, its extension `Θ↑` is a restricted QBF. -/
theorem extend_isRestricted (Θ : QBF3 V) : Θ.extend.IsRestricted := by
  intro σ hY
  rw [CNF.eval_eq_true_iff]
  intro c hc
  simp only [extend, List.mem_map] at hc
  rcases hc with ⟨i, hi, rfl⟩
  rw [Clause.eval_cons, Literal.eval_mk]
  have hvi : σ (Sum.inr i) = true :=
    hY (Sum.inr i) (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩))
  simp [hvi]

/-- Proposition 15 (`\label{prop:validityequivalence}`, lines 1329–1363): `Θ` and `Θ↑` are
validity-equivalent. -/
theorem extend_isValid_iff (Θ : QBF3 V) : Θ.extend.IsValid ↔ Θ.IsValid := by
  constructor
  · -- (`⇐` in paper: specialize all fresh `v_i` to `false`)
    rintro ⟨σX', hY'⟩
    refine ⟨fun v ↦ σX' (Sum.inl v), fun σY hσYX ↦ ?_⟩
    let τY : V ⊕ Fin Θ.matrix.length → Bool := fun w ↦
      match w with
      | .inl v => σY v
      | .inr _ => false
    have hτYX : ∀ x ∈ Θ.extend.varsX, τY x = σX' x := by
      intro x hx
      simp only [extend, List.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      exact hσYX v hv
    obtain ⟨σZ', hZX', hZY', heval'⟩ := hY' τY hτYX
    refine ⟨fun v ↦ σZ' (Sum.inl v), ?_, ?_, ?_⟩
    · intro x hx
      exact hZX' (Sum.inl x) (List.mem_map.2 ⟨x, hx, rfl⟩)
    · intro y hy
      exact hZY' (Sum.inl y) (List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩))
    · rw [CNF.eval_eq_true_iff] at heval' ⊢
      intro c hc
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 hc
      let idx : Fin Θ.matrix.length := ⟨i, hi.1⟩
      have hc' : ((Sum.inr idx, true) :: (Θ.matrix[idx]).relabel Sum.inl) ∈ Θ.extend.matrix :=
        List.mem_map.2 ⟨idx, List.mem_finRange _, rfl⟩
      have hsat := heval' _ hc'
      have hviFalse : σZ' (Sum.inr idx) = false :=
        hZY' (Sum.inr idx)
          (List.mem_append_right _ (List.mem_map.2 ⟨idx, List.mem_finRange _, rfl⟩))
      rw [Clause.eval_cons, Literal.eval_mk, hviFalse] at hsat
      have hrel : ((Θ.matrix[idx]).relabel Sum.inl).eval σZ' = true := by simpa using hsat
      rw [Clause.eval_relabel] at hrel
      simpa [idx, hi.2, Function.comp_def] using hrel
  · -- (`⇒` in paper: monotonicity of clause satisfaction)
    rintro ⟨σX, hY⟩
    refine ⟨fun w ↦ match w with | .inl v => σX v | .inr _ => false, fun σY' hσYX' ↦ ?_⟩
    have hagreeX : ∀ x ∈ Θ.varsX, σY' (Sum.inl x) = σX x := by
      intro x hx
      exact hσYX' (Sum.inl x) (List.mem_map.2 ⟨x, hx, rfl⟩)
    obtain ⟨σZ, hZX, hZY, heval⟩ := hY (fun v ↦ σY' (Sum.inl v)) hagreeX
    refine ⟨fun w ↦ match w with | .inl v => σZ v | .inr i => σY' (Sum.inr i), ?_, ?_, ?_⟩
    · intro x hx
      simp only [extend, List.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      exact hZX v hv
    · intro y hy
      simp only [extend, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩
      · exact hZY v hv
      · rfl
    · rw [CNF.eval_eq_true_iff] at heval ⊢
      intro c hc
      simp only [extend, List.mem_map] at hc
      rcases hc with ⟨i, _, rfl⟩
      rw [Clause.eval_cons, Clause.eval_relabel, Bool.or_eq_true]
      right
      exact heval (Θ.matrix[i]) (List.getElem_mem ..)

end QBF3

/-! ### Shen–Eiter Reduction from 3-QBF to ELP (Proposition 12 and Theorem 16) -/

/-- Atom universe for the Shen–Eiter ELP encoding of a 3-QBF over variables `V`: positive/negative
variable atoms `w`, `w̄` together with auxiliary atoms `U` and `V` (lines 1272–1290). -/
inductive ShenEiterAtom (V : Type u) where
  /-- Positive variable atom `w`. -/
  | pos (w : V)
  /-- Complementary variable atom `w̄`. -/
  | neg (w : V)
  /-- Unsatisfiability-flag atom `U`. -/
  | u
  /-- Auxiliary epistemic-constraint atom `V`. -/
  | v
  deriving DecidableEq

/-- The `^*` operator from lines 1282–1284: maps a positive literal `w` to `w̄`, and a negative
literal `¬w` to `w`. -/
def litStar {V : Type u} (l : Literal V) : ShenEiterAtom V :=
  if l.2 then .neg l.1 else .pos l.1

@[simp] theorem litStar_pos {V : Type u} (w : V) : litStar (w, true) = .neg w := by rfl

@[simp] theorem litStar_neg {V : Type u} (w : V) : litStar (w, false) = .pos w := by rfl

/-- The Shen–Eiter ELP `Π` constructed from a `QBF3` `Θ` (Proposition 12, lines 1267–1292). -/
def shenEiterELP {V : Type u} (Θ : QBF3 V) : ELP (ShenEiterAtom V) where
  rules :=
    (Θ.varsX.flatMap fun x ↦
      [{ head := [.pos x], body := [.epistemic ⟨(.neg x, true)⟩] },
       { head := [.neg x], body := [.epistemic ⟨(.pos x, true)⟩] }]) ++
    (Θ.varsY.flatMap fun y ↦
      [{ head := [.pos y], body := [.lit (.neg y, false)] },
       { head := [.neg y], body := [.lit (.pos y, false)] }]) ++
    (Θ.varsZ.map fun z ↦
      { head := [.pos z, .neg z], body := [] }) ++
    (Θ.matrix.map fun c ↦
      { head := [.u], body := c.map fun l ↦ .lit (litStar l, true) }) ++
    (Θ.varsZ.flatMap fun z ↦
      [{ head := [.pos z], body := [.lit (.u, true)] },
       { head := [.neg z], body := [.lit (.u, true)] }]) ++
    [{ head := [.v], body := [.epistemic ⟨(.v, true)⟩, .epistemic ⟨(.u, false)⟩] }]

section ShenEiterProof

variable {V : Type u}

private theorem mem_shenEiterELP_elits_iff (Θ : QBF3 V) (e : EpistemicLit (ShenEiterAtom V)) :
    e ∈ (shenEiterELP Θ).elits ↔
      (∃ x ∈ Θ.varsX, e = ⟨(.pos x, true)⟩ ∨ e = ⟨(.neg x, true)⟩) ∨
      e = ⟨(.v, true)⟩ ∨ e = ⟨(.u, false)⟩ := by
  rw [ELP.mem_elits_iff]
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr, her⟩
    rw [ElpRule.mem_elits_iff] at her
    rcases hr with (((((⟨x, hx, rfl | rfl⟩ | ⟨y, _, rfl | rfl⟩) | ⟨z, _, rfl⟩) |
      ⟨c, _, rfl⟩) | ⟨z, _, rfl | rfl⟩) | rfl)
    · left; refine ⟨x, hx, Or.inr ?_⟩; simpa using her
    · left; refine ⟨x, hx, Or.inl ?_⟩; simpa using her
    · simp at her
    · simp at her
    · simp at her
    · simp at her
    · simp at her
    · simp at her
    · right
      rcases her with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, ElpBodyElem.epistemic.injEq] at h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp at h
  · rintro (⟨x, hx, rfl | rfl⟩ | rfl | rfl)
    · refine ⟨{ head := [.neg x], body := [.epistemic ⟨(.pos x, true)⟩] }, ?_, ?_⟩
      · left; left; left; left; left; exact ⟨x, hx, Or.inr rfl⟩
      · rw [ElpRule.mem_elits_iff]; left; simp
    · refine ⟨{ head := [.pos x], body := [.epistemic ⟨(.neg x, true)⟩] }, ?_, ?_⟩
      · left; left; left; left; left; exact ⟨x, hx, Or.inl rfl⟩
      · rw [ElpRule.mem_elits_iff]; left; simp
    · refine ⟨{ head := [.v], body := [.epistemic ⟨(.v, true)⟩, .epistemic ⟨(.u, false)⟩] },
        Or.inr rfl, ?_⟩
      rw [ElpRule.mem_elits_iff]; left; simp
    · refine ⟨{ head := [.v], body := [.epistemic ⟨(.v, true)⟩, .epistemic ⟨(.u, false)⟩] },
        Or.inr rfl, ?_⟩
      rw [ElpRule.mem_elits_iff]; left; simp

/-- Helper: build the non-saturated answer set `M(σ)` corresponding to a satisfying assignment `σ`
for the Shen–Eiter ELP. -/
private def seModel (Θ : QBF3 V) (σ : V → Bool) : Set (ShenEiterAtom V) :=
  { a | (∃ w, (w ∈ Θ.varsX ∨ w ∈ Θ.varsY ∨ w ∈ Θ.varsZ) ∧
          ((a = .pos w ∧ σ w = true) ∨ (a = .neg w ∧ σ w = false))) }

/-- Helper: build the saturated set `M_sat(σX, σY)` containing all `Z`-atoms plus `U` and `V`. -/
private def seSatModel (Θ : QBF3 V) (σX σY : V → Bool) : Set (ShenEiterAtom V) :=
  { a | (∃ x ∈ Θ.varsX, (a = .pos x ∧ σX x = true) ∨ (a = .neg x ∧ σX x = false)) ∨
        (∃ y ∈ Θ.varsY, (a = .pos y ∧ σY y = true) ∨ (a = .neg y ∧ σY y = false)) ∨
        (∃ z ∈ Θ.varsZ, a = .pos z ∨ a = .neg z) ∨
        a = .u ∨ a = .v }

/-- Canonical guess `Φ(σX)` encoding an `X`-assignment `σX` together with `not V ∈ Φ` and
`not ¬U ∉ Φ`. -/
private def seGuess (Θ : QBF3 V) (σX : V → Bool) : Set (EpistemicLit (ShenEiterAtom V)) :=
  { e | (∃ x ∈ Θ.varsX, (σX x = true ∧ e = ⟨(.neg x, true)⟩) ∨
          (σX x = false ∧ e = ⟨(.pos x, true)⟩)) ∨
        e = ⟨(.v, true)⟩ }

private theorem litStar_mem_seModel_iff {Θ : QBF3 V} {σ : V → Bool}
    {l : Literal V} (hl : l.1 ∈ Θ.varsX ∨ l.1 ∈ Θ.varsY ∨ l.1 ∈ Θ.varsZ) :
    litStar l ∈ seModel Θ σ ↔ l.eval σ = false := by
  rcases l with ⟨w, pol⟩
  cases pol <;> simp [litStar, seModel, hl]

private theorem mem_se_xPos {Θ : QBF3 V} {x : V} (hx : x ∈ Θ.varsX) :
    { head := [.pos x], body := [.epistemic ⟨(.neg x, true)⟩] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, Or.inl rfl⟩))))

private theorem mem_se_xNeg {Θ : QBF3 V} {x : V} (hx : x ∈ Θ.varsX) :
    { head := [.neg x], body := [.epistemic ⟨(.pos x, true)⟩] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, Or.inr rfl⟩))))

private theorem mem_se_yPos {Θ : QBF3 V} {y : V} (hy : y ∈ Θ.varsY) :
    { head := [.pos y], body := [.lit (.neg y, false)] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, Or.inl rfl⟩))))

private theorem mem_se_yNeg {Θ : QBF3 V} {y : V} (hy : y ∈ Θ.varsY) :
    { head := [.neg y], body := [.lit (.pos y, false)] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, Or.inr rfl⟩))))

private theorem mem_se_zDisj {Θ : QBF3 V} {z : V} (hz : z ∈ Θ.varsZ) :
    { head := [.pos z, .neg z], body := [] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, hz, rfl⟩)))

private theorem mem_se_clause {Θ : QBF3 V} {c : Clause V} (hc : c ∈ Θ.matrix) :
    { head := [.u], body := c.map fun l ↦ .lit (litStar l, true) } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨c, hc, rfl⟩))

private theorem mem_se_zPosU {Θ : QBF3 V} {z : V} (hz : z ∈ Θ.varsZ) :
    { head := [.pos z], body := [.lit (.u, true)] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inr ⟨z, hz, Or.inl rfl⟩)

private theorem mem_se_zNegU {Θ : QBF3 V} {z : V} (hz : z ∈ Θ.varsZ) :
    { head := [.neg z], body := [.lit (.u, true)] } ∈ (shenEiterELP Θ).rules := by
  simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact Or.inl (Or.inr ⟨z, hz, Or.inr rfl⟩)

private theorem mem_se_vRule (Θ : QBF3 V) :
    { head := [.v], body := [.epistemic ⟨(.v, true)⟩, .epistemic ⟨(.u, false)⟩] } ∈
      (shenEiterELP Θ).rules := by
  simp [shenEiterELP]

private theorem mem_seGuess_pos_iff {Θ : QBF3 V} {σX : V → Bool} {x : V} (hx : x ∈ Θ.varsX) :
    (⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ↔ σX x = false := by
  constructor
  · rintro (⟨_, _, ⟨_, h⟩ | ⟨hf, h⟩⟩ | h) <;> cases h
    exact hf
  · intro hf; exact Or.inl ⟨x, hx, Or.inr ⟨hf, rfl⟩⟩

private theorem mem_seGuess_neg_iff {Θ : QBF3 V} {σX : V → Bool} {x : V} (hx : x ∈ Θ.varsX) :
    (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ↔ σX x = true := by
  constructor
  · rintro (⟨_, _, ⟨ht, h⟩ | ⟨_, h⟩⟩ | h) <;> cases h
    exact ht
  · intro ht; exact Or.inl ⟨x, hx, Or.inl ⟨ht, rfl⟩⟩

private theorem seModel_isAnswerSet {Θ : QBF3 V} (hΘ : Θ.WellFormed)
    {σX σ : V → Bool} (hσX : ∀ x ∈ Θ.varsX, σ x = σX x)
    (heval : Θ.matrix.eval σ = true) :
    ((shenEiterELP Θ).epistemicReduct (seGuess Θ σX)).IsAnswerSet (seModel Θ σ) := by
  simp only [FlpProgram.isAnswerSet_iff_eq_of_subset, ELP.mem_epistemicReduct_models_iff,
    ELP.mem_epistemicReduct_flpReduct_models_iff]
  have hguessPos := fun (x : V) (hx : x ∈ Θ.varsX) ↦
    mem_seGuess_pos_iff (Θ := Θ) (σX := σX) hx
  have hguessNeg := fun (x : V) (hx : x ∈ Θ.varsX) ↦
    mem_seGuess_neg_iff (Θ := Θ) (σX := σX) hx
  have hguessU : (⟨(.u, false)⟩ : EpistemicLit (ShenEiterAtom V)) ∉ seGuess Θ σX := by
    rintro (⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | h) <;> cases h
  have huNot : ShenEiterAtom.u ∉ seModel Θ σ := by
    rintro ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
  constructor
  · -- `seModel Θ σ` is a model of `Π^Φ`
    intro r hr
    rw [FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
    intro hbody
    simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨x, hx, rfl | rfl⟩ | ⟨y, hy, rfl | rfl⟩) | ⟨z, hz, rfl⟩) |
      ⟨c, hc, rfl⟩) | ⟨z, _, rfl | rfl⟩) | rfl)
    · have hb : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ∨
          ShenEiterAtom.neg x ∉ seModel Θ σ := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σX x
      · exfalso
        rcases hb with h1 | h2
        · rw [hguessNeg x hx] at h1; cases hval.symm.trans h1
        · exact h2 ⟨x, Or.inl hx, Or.inr ⟨rfl, by rw [hσX x hx, hval]⟩⟩
      · exact ⟨.pos x, by simp, ⟨x, Or.inl hx, Or.inl ⟨rfl, by rw [hσX x hx, hval]⟩⟩⟩
    · have hb : (⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ∨
          ShenEiterAtom.pos x ∉ seModel Θ σ := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σX x
      · exact ⟨.neg x, by simp, ⟨x, Or.inl hx, Or.inr ⟨rfl, by rw [hσX x hx, hval]⟩⟩⟩
      · exfalso
        rcases hb with h1 | h2
        · rw [hguessPos x hx] at h1; cases hval.symm.trans h1
        · exact h2 ⟨x, Or.inl hx, Or.inl ⟨rfl, by rw [hσX x hx, hval]⟩⟩
    · have hb : ShenEiterAtom.neg y ∉ seModel Θ σ := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σ y
      · exact (hb ⟨y, Or.inr (Or.inl hy), Or.inr ⟨rfl, hval⟩⟩).elim
      · exact ⟨.pos y, by simp, ⟨y, Or.inr (Or.inl hy), Or.inl ⟨rfl, hval⟩⟩⟩
    · have hb : ShenEiterAtom.pos y ∉ seModel Θ σ := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σ y
      · exact ⟨.neg y, by simp, ⟨y, Or.inr (Or.inl hy), Or.inr ⟨rfl, hval⟩⟩⟩
      · exact (hb ⟨y, Or.inr (Or.inl hy), Or.inl ⟨rfl, hval⟩⟩).elim
    · cases hval : σ z
      · exact ⟨.neg z, by simp, ⟨z, Or.inr (Or.inr hz), Or.inr ⟨rfl, hval⟩⟩⟩
      · exact ⟨.pos z, by simp, ⟨z, Or.inr (Or.inr hz), Or.inl ⟨rfl, hval⟩⟩⟩
    · exfalso
      rw [CNF.eval_eq_true_iff] at heval
      obtain ⟨l, hl, hleval⟩ := (Clause.eval_eq_true_iff σ c).1 (heval c hc)
      have hlvars : l.1 ∈ Θ.varsX ∨ l.1 ∈ Θ.varsY ∨ l.1 ∈ Θ.varsZ :=
        hΘ.vars_subset l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
      have hlmem : litStar l ∈ seModel Θ σ := by
        have h := hbody ((ElpBodyElem.lit (litStar l, true)).reduct (seGuess Θ σX))
          (by
            rw [ElpRule.reduct_body]
            exact List.mem_map.2 ⟨.lit (litStar l, true), List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩)
        simpa [ElpBodyElem.holds_reduct_iff] using h
      rw [litStar_mem_seModel_iff hlvars] at hlmem
      have htrue : l.eval σ = true := (Literal.eval_eq_true_iff σ l).2 hleval
      rw [htrue] at hlmem
      cases hlmem
    · exfalso
      have : ShenEiterAtom.u ∈ seModel Θ σ := by simpa [ElpBodyElem.holds_reduct_iff] using hbody
      exact huNot this
    · exfalso
      have : ShenEiterAtom.u ∈ seModel Θ σ := by simpa [ElpBodyElem.holds_reduct_iff] using hbody
      exact huNot this
    · exfalso
      have h := hbody ((ElpBodyElem.epistemic ⟨(.u, false)⟩).reduct (seGuess Θ σX)) (by simp)
      rw [ElpBodyElem.holds_reduct_iff] at h
      rcases h with h1 | h2
      · exact hguessU h1
      · exact huNot h2
  · -- Minimality: any `N ⊆ seModel Θ σ` modelling the FLP-reduct equals `seModel Θ σ`
    intro N hNsub hNmod
    apply Set.Subset.antisymm hNsub
    rintro a ⟨w, hwX | hwY | hwZ, ⟨rfl, hσw⟩ | ⟨rfl, hσw⟩⟩
    · have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_xPos hwX)
        (by
          rw [FlpRule.bodyHolds_iff]
          simp [ElpBodyElem.holds_reduct_iff, hguessNeg w hwX, ← hσX w hwX, hσw]))
      have := hrule (by
        rw [FlpRule.bodyHolds_iff]
        simp [ElpBodyElem.holds_reduct_iff, hguessNeg w hwX, ← hσX w hwX, hσw])
      simpa using this
    · have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_xNeg hwX)
        (by
          rw [FlpRule.bodyHolds_iff]
          simp [ElpBodyElem.holds_reduct_iff, hguessPos w hwX, ← hσX w hwX, hσw]))
      have := hrule (by
        rw [FlpRule.bodyHolds_iff]
        simp [ElpBodyElem.holds_reduct_iff, hguessPos w hwX, ← hσX w hwX, hσw])
      simpa using this
    · have hnegNot : ShenEiterAtom.neg w ∉ seModel Θ σ := by
        rintro ⟨w', _, ⟨h, _⟩ | ⟨h, hval⟩⟩
        · cases h
        · cases h; rw [hσw] at hval; cases hval
      have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_yPos hwY)
        (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hnegNot]))
      have hnegN : ShenEiterAtom.neg w ∉ N := fun h ↦ hnegNot (hNsub h)
      have := hrule (by
        rw [FlpRule.bodyHolds_iff]
        simp [ElpBodyElem.holds_reduct_iff, hnegN])
      simpa using this
    · have hposNot : ShenEiterAtom.pos w ∉ seModel Θ σ := by
        rintro ⟨w', _, ⟨h, hval⟩ | ⟨h, _⟩⟩
        · cases h; rw [hσw] at hval; cases hval
        · cases h
      have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_yNeg hwY)
        (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hposNot]))
      have hposN : ShenEiterAtom.pos w ∉ N := fun h ↦ hposNot (hNsub h)
      have := hrule (by
        rw [FlpRule.bodyHolds_iff]
        simp [ElpBodyElem.holds_reduct_iff, hposN])
      simpa using this
    · have hnegNot : ShenEiterAtom.neg w ∉ seModel Θ σ := by
        rintro ⟨w', _, ⟨h, _⟩ | ⟨h, hval⟩⟩
        · cases h
        · cases h; rw [hσw] at hval; cases hval
      have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_zDisj hwZ)
        (by rw [FlpRule.bodyHolds_iff]; simp))
      obtain ⟨b, hb, hbN⟩ := hrule (by rw [FlpRule.bodyHolds_iff]; simp)
      simp only [ElpRule.reduct_head, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hbN
      · exact (hnegNot (hNsub hbN)).elim
    · have hposNot : ShenEiterAtom.pos w ∉ seModel Θ σ := by
        rintro ⟨w', _, ⟨h, hval⟩ | ⟨h, _⟩⟩
        · cases h; rw [hσw] at hval; cases hval
        · cases h
      have hrule := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_zDisj hwZ)
        (by rw [FlpRule.bodyHolds_iff]; simp))
      obtain ⟨b, hb, hbN⟩ := hrule (by rw [FlpRule.bodyHolds_iff]; simp)
      simp only [ElpRule.reduct_head, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hposNot (hNsub hbN)).elim
      · exact hbN

private theorem seSatModel_isAnswerSet_of_unsat {Θ : QBF3 V} (hΘ : Θ.WellFormed)
    {σX σY : V → Bool}
    (hunsat : ∀ σZ : V → Bool, (∀ x ∈ Θ.varsX, σZ x = σX x) →
      (∀ y ∈ Θ.varsY, σZ y = σY y) → Θ.matrix.eval σZ = false) :
    ((shenEiterELP Θ).epistemicReduct (seGuess Θ σX)).IsAnswerSet (seSatModel Θ σX σY) := by
  classical
  simp only [FlpProgram.isAnswerSet_iff_eq_of_subset, ELP.mem_epistemicReduct_models_iff,
    ELP.mem_epistemicReduct_flpReduct_models_iff]
  have hguessPos := fun (x : V) (hx : x ∈ Θ.varsX) ↦
    mem_seGuess_pos_iff (Θ := Θ) (σX := σX) hx
  have hguessNeg := fun (x : V) (hx : x ∈ Θ.varsX) ↦
    mem_seGuess_neg_iff (Θ := Θ) (σX := σX) hx
  have hguessV : (⟨(.v, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX := Or.inr rfl
  constructor
  · -- `seSatModel` is a model of `Π^Φ`
    intro r hr
    rw [FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
    intro hbody
    simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨x, hx, rfl | rfl⟩ | ⟨y, hy, rfl | rfl⟩) | ⟨z, hz, rfl⟩) |
      ⟨c, _, rfl⟩) | ⟨z, hz, rfl | rfl⟩) | rfl)
    · have hb : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ∨
          ShenEiterAtom.neg x ∉ seSatModel Θ σX σY := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σX x
      · exfalso
        rcases hb with h1 | h2
        · rw [hguessNeg x hx] at h1; cases hval.symm.trans h1
        · exact h2 (Or.inl ⟨x, hx, Or.inr ⟨rfl, hval⟩⟩)
      · exact ⟨.pos x, by simp, Or.inl ⟨x, hx, Or.inl ⟨rfl, hval⟩⟩⟩
    · have hb : (⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX ∨
          ShenEiterAtom.pos x ∉ seSatModel Θ σX σY := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σX x
      · exact ⟨.neg x, by simp, Or.inl ⟨x, hx, Or.inr ⟨rfl, hval⟩⟩⟩
      · exfalso
        rcases hb with h1 | h2
        · rw [hguessPos x hx] at h1; cases hval.symm.trans h1
        · exact h2 (Or.inl ⟨x, hx, Or.inl ⟨rfl, hval⟩⟩)
    · have hb : ShenEiterAtom.neg y ∉ seSatModel Θ σX σY := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σY y
      · exact (hb (Or.inr (Or.inl ⟨y, hy, Or.inr ⟨rfl, hval⟩⟩))).elim
      · exact ⟨.pos y, by simp, Or.inr (Or.inl ⟨y, hy, Or.inl ⟨rfl, hval⟩⟩)⟩
    · have hb : ShenEiterAtom.pos y ∉ seSatModel Θ σX σY := by
        simpa [ElpBodyElem.holds_reduct_iff] using hbody
      cases hval : σY y
      · exact ⟨.neg y, by simp, Or.inr (Or.inl ⟨y, hy, Or.inr ⟨rfl, hval⟩⟩)⟩
      · exact (hb (Or.inr (Or.inl ⟨y, hy, Or.inl ⟨rfl, hval⟩⟩))).elim
    · exact ⟨.pos z, by simp, Or.inr (Or.inr (Or.inl ⟨z, hz, Or.inl rfl⟩))⟩
    · exact ⟨.u, by simp, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.pos z, by simp, Or.inr (Or.inr (Or.inl ⟨z, hz, Or.inl rfl⟩))⟩
    · exact ⟨.neg z, by simp, Or.inr (Or.inr (Or.inl ⟨z, hz, Or.inr rfl⟩))⟩
    · exact ⟨.v, by simp, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  · -- Minimality of `seSatModel`
    intro N hNsub hNmod
    have hXmem : ∀ x ∈ Θ.varsX,
        (σX x = true → ShenEiterAtom.pos x ∈ N) ∧
        (σX x = false → ShenEiterAtom.neg x ∈ N) := by
      intro x hx
      constructor
      · intro ht
        have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_xPos hx)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hguessNeg x hx, ht]))
        simpa using hr (by
          rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hguessNeg x hx, ht])
      · intro hf
        have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_xNeg hx)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hguessPos x hx, hf]))
        simpa using hr (by
          rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hguessPos x hx, hf])
    have hYmem : ∀ y ∈ Θ.varsY,
        (σY y = true → ShenEiterAtom.pos y ∈ N) ∧
        (σY y = false → ShenEiterAtom.neg y ∈ N) := by
      intro y hy
      constructor
      · intro ht
        have hnotNeg : ShenEiterAtom.neg y ∉ seSatModel Θ σX σY := by
          rintro (⟨x, hx, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨y', _, ⟨h, _⟩ | ⟨h, hv⟩⟩ |
            ⟨z, hz, h | h⟩ | h | h)
          · cases h
          · cases h; exact hΘ.disjXY hx hy
          · cases h
          · cases h; rw [ht] at hv; cases hv
          · cases h
          · cases h; exact hΘ.disjYZ hy hz
          · cases h
          · cases h
        have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_yPos hy)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hnotNeg]))
        have hnegN : ShenEiterAtom.neg y ∉ N := fun h ↦ hnotNeg (hNsub h)
        simpa using hr (by
          rw [FlpRule.bodyHolds_iff]
          simp [ElpBodyElem.holds_reduct_iff, hnegN])
      · intro hf
        have hnotPos : ShenEiterAtom.pos y ∉ seSatModel Θ σX σY := by
          rintro (⟨x, hx, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨y', _, ⟨h, hv⟩ | ⟨h, _⟩⟩ |
            ⟨z, hz, h | h⟩ | h | h)
          · cases h; exact hΘ.disjXY hx hy
          · cases h
          · cases h; rw [hf] at hv; cases hv
          · cases h
          · cases h; exact hΘ.disjYZ hy hz
          · cases h
          · cases h
          · cases h
        have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_yNeg hy)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hnotPos]))
        have hposN : ShenEiterAtom.pos y ∉ N := fun h ↦ hnotPos (hNsub h)
        simpa using hr (by
          rw [FlpRule.bodyHolds_iff]
          simp [ElpBodyElem.holds_reduct_iff, hposN])
    have hZmem : ∀ z ∈ Θ.varsZ, ShenEiterAtom.pos z ∈ N ∨ ShenEiterAtom.neg z ∈ N := by
      intro z hz
      have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_zDisj hz)
        (by rw [FlpRule.bodyHolds_iff]; simp))
      obtain ⟨b, hb, hbN⟩ := hr (by rw [FlpRule.bodyHolds_iff]; simp)
      simp only [ElpRule.reduct_head, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact Or.inl hbN
      · exact Or.inr hbN
    -- Extract an assignment `σZ` agreeing with `σX`, `σY`, and `N` on `Z`.
    let σZ : V → Bool := fun w ↦
      if w ∈ Θ.varsX then σX w
      else if w ∈ Θ.varsY then σY w
      else decide (ShenEiterAtom.pos w ∈ N)
    have hσZX : ∀ x ∈ Θ.varsX, σZ x = σX x := fun x hx ↦ by simp [σZ, hx]
    have hσZY : ∀ y ∈ Θ.varsY, σZ y = σY y := fun y hy ↦ by
      have hnotX : y ∉ Θ.varsX := fun h ↦ hΘ.disjXY h hy
      simp [σZ, hnotX, hy]
    have hfalse : Θ.matrix.eval σZ = false := hunsat σZ hσZX hσZY
    have hexistsC : ∃ c ∈ Θ.matrix, c.eval σZ = false := by
      by_contra hall
      push Not at hall
      have htrue : Θ.matrix.eval σZ = true :=
        (CNF.eval_eq_true_iff σZ Θ.matrix).2 fun c hc ↦
          Bool.eq_true_of_not_eq_false (hall c hc)
      rw [htrue] at hfalse
      cases hfalse
    obtain ⟨c, hc, hcFalse⟩ := hexistsC
    have hlitsInN : ∀ l ∈ c, litStar l ∈ N := by
      intro l hl
      have hlFalse : l.eval σZ = false := by
        by_contra hne
        have htr : l.eval σZ = true := Bool.eq_true_of_not_eq_false hne
        have hct : c.eval σZ = true :=
          (Clause.eval_eq_true_iff σZ c).2 ⟨l, hl, (Literal.eval_eq_true_iff σZ l).1 htr⟩
        rw [hct] at hcFalse
        cases hcFalse
      have hwVars : l.1 ∈ Θ.varsX ∨ l.1 ∈ Θ.varsY ∨ l.1 ∈ Θ.varsZ :=
        hΘ.vars_subset l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
      rcases l with ⟨w, pol⟩
      rcases hwVars with hwX | hwY | hwZ
      · have hval : σZ w = σX w := hσZX w hwX
        cases pol
        · have hXt : σX w = true := by
            simp only [Literal.eval_mk, hval, beq_false, Bool.not_eq_false'] at hlFalse
            exact hlFalse
          exact (hXmem w hwX).1 hXt
        · have hXf : σX w = false := by
            simp only [Literal.eval_mk, hval, beq_true] at hlFalse
            exact hlFalse
          exact (hXmem w hwX).2 hXf
      · have hval : σZ w = σY w := hσZY w hwY
        cases pol
        · have hYt : σY w = true := by
            simp only [Literal.eval_mk, hval, beq_false, Bool.not_eq_false'] at hlFalse
            exact hlFalse
          exact (hYmem w hwY).1 hYt
        · have hYf : σY w = false := by
            simp only [Literal.eval_mk, hval, beq_true] at hlFalse
            exact hlFalse
          exact (hYmem w hwY).2 hYf
      · have hnotX : w ∉ Θ.varsX := fun h ↦ hΘ.disjXZ h hwZ
        have hnotY : w ∉ Θ.varsY := fun h ↦ hΘ.disjYZ h hwZ
        have hval : σZ w = decide (ShenEiterAtom.pos w ∈ N) := by simp [σZ, hnotX, hnotY]
        cases pol
        · have hposN : ShenEiterAtom.pos w ∈ N := by
            simp only [Literal.eval_mk, hval, beq_false, Bool.not_eq_false',
              decide_eq_true_eq] at hlFalse
            exact hlFalse
          exact hposN
        · have hposNot : ShenEiterAtom.pos w ∉ N := by
            simp only [Literal.eval_mk, hval, beq_true, decide_eq_false_iff_not] at hlFalse
            exact hlFalse
          exact (hZmem w hwZ).resolve_left hposNot
    -- Rule (R4) for `c` derives `U ∈ N`.
    have huN : ShenEiterAtom.u ∈ N := by
      have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_clause hc)
        (by
          rw [FlpRule.bodyHolds_iff]
          intro l hl
          simp only [ElpRule.reduct_body, List.mem_map] at hl
          rcases hl with ⟨_, ⟨lit, hlit, rfl⟩, rfl⟩
          simpa [ElpBodyElem.holds_reduct_iff] using hNsub (hlitsInN lit hlit)))
      have := hr (by
        rw [FlpRule.bodyHolds_iff]
        intro l hl
        simp only [ElpRule.reduct_body, List.mem_map] at hl
        rcases hl with ⟨_, ⟨lit, hlit, rfl⟩, rfl⟩
        simpa [ElpBodyElem.holds_reduct_iff] using hlitsInN lit hlit)
      simpa using this
    -- Rules (R5) derive all `z, z̄ ∈ N`, and (R6) derives `V ∈ N`.
    have hZall : ∀ z ∈ Θ.varsZ, ShenEiterAtom.pos z ∈ N ∧ ShenEiterAtom.neg z ∈ N := by
      intro z hz
      constructor
      · have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_zPosU hz)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hNsub huN]))
        simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, huN])
      · have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_zNegU hz)
          (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hNsub huN]))
        simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, huN])
    have hvN : ShenEiterAtom.v ∈ N := by
      have hr := (FlpRule.isModel_iff _ _).1 (hNmod _ (mem_se_vRule Θ)
        (by
          rw [FlpRule.bodyHolds_iff]
          intro l hl
          simp only [ElpRule.reduct_body, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with ⟨_, rfl | rfl, rfl⟩
          · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inl hguessV
          · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inr (hNsub huN)))
      have := hr (by
        rw [FlpRule.bodyHolds_iff]
        intro l hl
        simp only [ElpRule.reduct_body, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with ⟨_, rfl | rfl, rfl⟩
        · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inl hguessV
        · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inr huN)
      simpa using this
    apply Set.Subset.antisymm hNsub
    rintro a (⟨x, hx, ⟨rfl, ht⟩ | ⟨rfl, hf⟩⟩ | ⟨y, hy, ⟨rfl, ht⟩ | ⟨rfl, hf⟩⟩ |
      ⟨z, hz, rfl | rfl⟩ | rfl | rfl)
    · exact (hXmem x hx).1 ht
    · exact (hXmem x hx).2 hf
    · exact (hYmem y hy).1 ht
    · exact (hYmem y hy).2 hf
    · exact (hZall z hz).1
    · exact (hZall z hz).2
    · exact huN
    · exact hvN

/-- Helper: removing an unsupported atom `a` whose defining rule bodies fail in `M` preserves
models of the FLP-reduct of `M`. -/
private theorem erase_from_flpReduct_model {Θ : QBF3 V} {Φ : Set (EpistemicLit (ShenEiterAtom V))}
    {M : Set (ShenEiterAtom V)} {a : ShenEiterAtom V}
    (hMmod : M ∈ ((shenEiterELP Θ).epistemicReduct Φ).models)
    (hnoHead : ∀ r ∈ (shenEiterELP Θ).rules,
      (r.reduct Φ).BodyHolds M → a ∈ r.head → ∃ b ∈ r.head, b ≠ a ∧ b ∈ M) :
    M \ {a} ∈ (((shenEiterELP Θ).epistemicReduct Φ).flpReduct M).models := by
  rw [ELP.mem_epistemicReduct_flpReduct_models_iff]
  intro r hr hbodyM
  rw [FlpRule.isModel_iff]
  intro _
  have hMrule := (FlpRule.isModel_iff _ _).1 ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod r hr)
  obtain ⟨b, hb, hbM⟩ := hMrule hbodyM
  rw [ElpRule.reduct_head] at hb ⊢
  by_cases hba : b = a
  · subst hba
    obtain ⟨c, hc, hca, hcM⟩ := hnoHead r hr hbodyM hb
    exact ⟨c, hc, hcM, hca⟩
  · exact ⟨b, hb, hbM, hba⟩

/-- Full characterization of Proposition 12: for any well-formed
`3,∃`-QBF `Θ`, the Shen–Eiter ELP `shenEiterELP Θ` is consistent iff `Θ` is valid. -/
theorem shenEiterELP_isConsistent_iff {Θ : QBF3 V} (hΘ : Θ.WellFormed) :
    (shenEiterELP Θ).IsConsistent ↔ Θ.IsValid := by
  classical
  rw [ELP.isConsistent_iff]
  constructor
  · -- (`⇒`) Candidate world view of `shenEiterELP Θ` yields validity of `Θ`.
    rintro ⟨Φ, ℳ, hcwv⟩
    obtain ⟨hΦsub, rfl, ⟨M₀, hM₀⟩, h2, h3⟩ := (ELP.isCandidateWorldView_iff ..).1 hcwv
    have hM₀as := (FlpProgram.mem_answerSets_iff _ _).1 hM₀
    have hM₀mod := ((FlpProgram.isAnswerSet_iff _ _).1 hM₀as).1
    have hM₀min := ((FlpProgram.isAnswerSet_iff_eq_of_subset _ _).1 hM₀as).2
    -- Step 1: `not V ∈ Φ` and `not ¬U ∉ Φ`.
    have hvElit : (⟨(.v, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ (shenEiterELP Θ).elits :=
      (mem_shenEiterELP_elits_iff Θ _).2 (Or.inr (Or.inl rfl))
    have huElit : (⟨(.u, false)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ (shenEiterELP Θ).elits :=
      (mem_shenEiterELP_elits_iff Θ _).2 (Or.inr (Or.inr rfl))
    have hvInΦ : (⟨(.v, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ Φ := by
      by_contra hvNot
      have hvM₀ : ShenEiterAtom.v ∈ M₀ := by
        simpa using h3 ⟨(.v, true)⟩ ⟨hvElit, hvNot⟩ M₀ hM₀
      have hsubMod : M₀ \ {.v} ∈ (((shenEiterELP Θ).epistemicReduct Φ).flpReduct M₀).models := by
        apply erase_from_flpReduct_model hM₀mod
        intro r hr hbodyM hvr
        simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with (((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl) <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hvr
        rw [FlpRule.bodyHolds_iff] at hbodyM
        have h1 := hbodyM ((ElpBodyElem.epistemic ⟨(.v, true)⟩).reduct Φ) (by simp)
        rw [ElpBodyElem.holds_reduct_iff] at h1
        rcases h1 with h | h
        · exact (hvNot h).elim
        · exact (h hvM₀).elim
      have hEq : M₀ \ {.v} = M₀ := hM₀min (M₀ \ {.v}) Set.sdiff_subset hsubMod
      have hmem : ShenEiterAtom.v ∈ M₀ \ {.v} := by rwa [hEq]
      exact hmem.2 rfl
    have huNotΦ : (⟨(.u, false)⟩ : EpistemicLit (ShenEiterAtom V)) ∉ Φ := by
      intro huInΦ
      obtain ⟨M, hM, hvNotM⟩ := h2 ⟨(.v, true)⟩ hvInΦ
      have hMas := (FlpProgram.mem_answerSets_iff _ _).1 hM
      have hMmod := ((FlpProgram.isAnswerSet_iff _ _).1 hMas).1
      have hrule := (FlpRule.isModel_iff _ _).1
        ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_vRule Θ))
      have hvM : ShenEiterAtom.v ∈ M := by
        have := hrule (by
          rw [FlpRule.bodyHolds_iff]
          intro l hl
          simp only [ElpRule.reduct_body, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with ⟨_, rfl | rfl, rfl⟩
          · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inl hvInΦ
          · rw [ElpBodyElem.holds_reduct_iff]; exact Or.inl huInΦ)
        simpa using this
      exact hvNotM (by simpa using hvM)
    have hallUnot : ∀ M ∈ ((shenEiterELP Θ).epistemicReduct Φ).answerSets,
        ShenEiterAtom.u ∉ M := by
      intro M hM
      simpa using h3 ⟨(.u, false)⟩ ⟨huElit, huNotΦ⟩ M hM
    -- Step 2: For each `x ∈ X`, exactly one of `not x, not x̄` lies in `Φ`.
    have hXexcl : ∀ x ∈ Θ.varsX,
        ((⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ Φ ↔
          (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∉ Φ) := by
      intro x hx
      constructor
      · intro hpos hneg
        obtain ⟨M, hM, hxNotM⟩ := h2 ⟨(.pos x, true)⟩ hpos
        have hMas := (FlpProgram.mem_answerSets_iff _ _).1 hM
        have hMmod := ((FlpProgram.isAnswerSet_iff _ _).1 hMas).1
        have hrule := (FlpRule.isModel_iff _ _).1
          ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_xPos hx))
        have hxM : ShenEiterAtom.pos x ∈ M := by
          have := hrule (by
            rw [FlpRule.bodyHolds_iff]
            simp [ElpBodyElem.holds_reduct_iff, hneg])
          simpa using this
        exact hxNotM (by simpa using hxM)
      · intro hnegNot
        by_contra hposNot
        have hxPosEl : (⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈
            (shenEiterELP Θ).elits :=
          (mem_shenEiterELP_elits_iff Θ _).2 (Or.inl ⟨x, hx, Or.inl rfl⟩)
        have hxNegEl : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈
            (shenEiterELP Θ).elits :=
          (mem_shenEiterELP_elits_iff Θ _).2 (Or.inl ⟨x, hx, Or.inr rfl⟩)
        have hxPosM₀ : ShenEiterAtom.pos x ∈ M₀ := by
          simpa using h3 ⟨(.pos x, true)⟩ ⟨hxPosEl, hposNot⟩ M₀ hM₀
        have hxNegM₀ : ShenEiterAtom.neg x ∈ M₀ := by
          simpa using h3 ⟨(.neg x, true)⟩ ⟨hxNegEl, hnegNot⟩ M₀ hM₀
        have hsubMod :
            M₀ \ {.pos x} ∈ (((shenEiterELP Θ).epistemicReduct Φ).flpReduct M₀).models := by
          apply erase_from_flpReduct_model hM₀mod
          intro r hr hbodyM hb
          exfalso
          simp only [shenEiterELP, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with (((((⟨x', hx', rfl | rfl⟩ | ⟨y, hy, rfl | rfl⟩) | ⟨z, hz, rfl⟩) |
            ⟨_, _, rfl⟩) | ⟨z, hz, rfl | rfl⟩) | rfl)
          · have hxx' : x = x' := by simpa using hb
            subst hxx'
            rw [FlpRule.bodyHolds_iff] at hbodyM
            have h1 : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ Φ ∨
                ShenEiterAtom.neg x ∉ M₀ := by
              simpa [ElpBodyElem.holds_reduct_iff] using hbodyM
            exact h1.elim hnegNot (fun h ↦ h hxNegM₀)
          · simp at hb
          · have hxy : x = y := by simpa using hb
            subst hxy; exact hΘ.disjXY hx hy
          · simp at hb
          · have hxz : x = z := by simpa using hb
            subst hxz; exact hΘ.disjXZ hx hz
          · simp at hb
          · have hxz : x = z := by simpa using hb
            subst hxz; exact hΘ.disjXZ hx hz
          · simp at hb
          · simp at hb
        have hEq : M₀ \ {.pos x} = M₀ := hM₀min (M₀ \ {.pos x}) Set.sdiff_subset hsubMod
        have hmem : ShenEiterAtom.pos x ∈ M₀ \ {.pos x} := by rwa [hEq]
        exact hmem.2 rfl
    -- Step 3: `Φ = seGuess Θ σX` where `σX x := decide (⟨(.neg x, true)⟩ ∈ Φ)`.
    let σX : V → Bool := fun x ↦ decide ((⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ Φ)
    have hΦeq : Φ = seGuess Θ σX := by
      ext e
      constructor
      · intro he
        rcases (mem_shenEiterELP_elits_iff Θ e).1 (hΦsub he) with ⟨x, hx, rfl | rfl⟩ | rfl | rfl
        · left; refine ⟨x, hx, Or.inr ⟨?_, rfl⟩⟩
          have hnotNeg : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∉ Φ :=
            (hXexcl x hx).1 he
          simp [σX, hnotNeg]
        · left; exact ⟨x, hx, Or.inl ⟨by simp [σX, he], rfl⟩⟩
        · exact Or.inr rfl
        · exact (huNotΦ he).elim
      · rintro (⟨x, hx, ⟨ht, rfl⟩ | ⟨hf, rfl⟩⟩ | rfl)
        · exact of_decide_eq_true ht
        · exact (hXexcl x hx).2 (of_decide_eq_false hf)
        · exact hvInΦ
    rw [hΦeq] at hallUnot
    -- Step 4: For every `σY`, if no `σZ` satisfies `φ`, then `seSatModel` has `U`.
    refine ⟨σX, fun σY _ ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hunsat : ∀ σZ : V → Bool, (∀ x ∈ Θ.varsX, σZ x = σX x) →
        (∀ y ∈ Θ.varsY, σZ y = σY y) → Θ.matrix.eval σZ = false := fun σZ h1 h2 ↦
      Bool.eq_false_iff.2 (hnone σZ h1 h2)
    have hsatAS := seSatModel_isAnswerSet_of_unsat hΘ hunsat
    have huNot := hallUnot (seSatModel Θ σX σY) ((FlpProgram.mem_answerSets_iff _ _).2 hsatAS)
    exact huNot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · -- (`⇐`) Validity of `Θ` yields candidate world view with `Φ = seGuess Θ σX`.
    rintro ⟨σX, hY⟩
    refine ⟨seGuess Θ σX, ((shenEiterELP Θ).epistemicReduct (seGuess Θ σX)).answerSets,
      (ELP.isCandidateWorldView_iff ..).2 ⟨?_, rfl, ?_, ?_, ?_⟩⟩
    · -- `seGuess Θ σX ⊆ elits`
      rintro e (⟨x, hx, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | rfl)
      · exact (mem_shenEiterELP_elits_iff Θ _).2 (Or.inl ⟨x, hx, Or.inr rfl⟩)
      · exact (mem_shenEiterELP_elits_iff Θ _).2 (Or.inl ⟨x, hx, Or.inl rfl⟩)
      · exact (mem_shenEiterELP_elits_iff Θ _).2 (Or.inr (Or.inl rfl))
    · -- Nonempty: pick `σY := σX`, obtain `σZ`, get `seModel Θ σZ ∈ AS(Π^Φ)`.
      obtain ⟨σZ, hZX, _, heval⟩ := hY σX (fun _ _ ↦ rfl)
      exact ⟨seModel Θ σZ, (FlpProgram.mem_answerSets_iff _ _).2
        (seModel_isAnswerSet hΘ hZX heval)⟩
    · -- Condition (2): `seModel Θ σZ` falsifies every `e ∈ seGuess Θ σX`.
      obtain ⟨σZ, hZX, _, heval⟩ := hY σX (fun _ _ ↦ rfl)
      have hM₀ : seModel Θ σZ ∈ ((shenEiterELP Θ).epistemicReduct (seGuess Θ σX)).answerSets :=
        (FlpProgram.mem_answerSets_iff _ _).2 (seModel_isAnswerSet hΘ hZX heval)
      rintro e (⟨x, hx, ⟨ht, rfl⟩ | ⟨hf, rfl⟩⟩ | rfl)
      · refine ⟨seModel Θ σZ, hM₀, ?_⟩
        simp only [literalHolds_pos]
        rintro ⟨w, _, ⟨h, _⟩ | ⟨h, hval⟩⟩
        · cases h
        · cases h; rw [hZX x hx, ht] at hval; cases hval
      · refine ⟨seModel Θ σZ, hM₀, ?_⟩
        simp only [literalHolds_pos]
        rintro ⟨w, _, ⟨h, hval⟩ | ⟨h, _⟩⟩
        · cases h; rw [hZX x hx, hf] at hval; cases hval
        · cases h
      · refine ⟨seModel Θ σZ, hM₀, ?_⟩
        simp only [literalHolds_pos]
        rintro ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
    · -- Condition (3): in every `M ∈ AS(Π^Φ)`, `U ∉ M` and `M` agrees with `σX` on `X`.
      intro e ⟨heElit, heNotΦ⟩ M hM
      have hMas := (FlpProgram.mem_answerSets_iff _ _).1 hM
      have hMmod := ((FlpProgram.isAnswerSet_iff _ _).1 hMas).1
      have hMmin := ((FlpProgram.isAnswerSet_iff_eq_of_subset _ _).1 hMas).2
      have hXInM : ∀ x ∈ Θ.varsX,
          (σX x = true → ShenEiterAtom.pos x ∈ M) ∧
          (σX x = false → ShenEiterAtom.neg x ∈ M) := by
        intro x hx
        constructor
        · intro ht
          have hr := (FlpRule.isModel_iff _ _).1
            ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_xPos hx))
          have hmem : (⟨(.neg x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX :=
            Or.inl ⟨x, hx, Or.inl ⟨ht, rfl⟩⟩
          simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hmem])
        · intro hf
          have hr := (FlpRule.isModel_iff _ _).1
            ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_xNeg hx))
          have hmem : (⟨(.pos x, true)⟩ : EpistemicLit (ShenEiterAtom V)) ∈ seGuess Θ σX :=
            Or.inl ⟨x, hx, Or.inr ⟨hf, rfl⟩⟩
          simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hmem])
      rcases (mem_shenEiterELP_elits_iff Θ e).1 heElit with ⟨x, hx, rfl | rfl⟩ | rfl | rfl
      · -- `e = not pos x ∉ Φ` ⇒ `σX x = true` ⇒ `pos x ∈ M`
        have ht : σX x = true := by
          cases hval : σX x
          · exact (heNotΦ (Or.inl ⟨x, hx, Or.inr ⟨hval, rfl⟩⟩)).elim
          · rfl
        simpa using (hXInM x hx).1 ht
      · -- `e = not neg x ∉ Φ` ⇒ `σX x = false` ⇒ `neg x ∈ M`
        have hf : σX x = false := by
          cases hval : σX x
          · rfl
          · exact (heNotΦ (Or.inl ⟨x, hx, Or.inl ⟨hval, rfl⟩⟩)).elim
        simpa using (hXInM x hx).2 hf
      · exact (heNotΦ (Or.inr rfl)).elim
      · -- `e = not ¬U ∉ Φ`: prove `U ∉ M`!
        simp only [literalHolds_neg]
        intro huM
        -- From `U ∈ M`, Rules (R5) give all `z, z̄ ∈ M`.
        have hZboth : ∀ z ∈ Θ.varsZ, ShenEiterAtom.pos z ∈ M ∧ ShenEiterAtom.neg z ∈ M := by
          intro z hz
          constructor
          · have hr := (FlpRule.isModel_iff _ _).1
              ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_zPosU hz))
            simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, huM])
          · have hr := (FlpRule.isModel_iff _ _).1
              ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_zNegU hz))
            simpa using hr (by rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, huM])
        -- For every `y ∈ Y`, at least one of `pos y, neg y` lies in `M`.
        have hYsome : ∀ y ∈ Θ.varsY, ShenEiterAtom.pos y ∈ M ∨ ShenEiterAtom.neg y ∈ M := by
          intro y hy
          by_cases hneg : ShenEiterAtom.neg y ∈ M
          · exact Or.inr hneg
          · left
            have hr := (FlpRule.isModel_iff _ _).1
              ((ELP.mem_epistemicReduct_models_iff ..).1 hMmod _ (mem_se_yPos hy))
            simpa using hr (by
              rw [FlpRule.bodyHolds_iff]; simp [ElpBodyElem.holds_reduct_iff, hneg])
        -- Extract `σY` consistent with `σX` on `X` and `M` on `Y`.
        let σY : V → Bool := fun w ↦
          if w ∈ Θ.varsX then σX w else decide (ShenEiterAtom.pos w ∈ M)
        have hσYX : ∀ x ∈ Θ.varsX, σY x = σX x := fun x hx ↦ by simp [σY, hx]
        obtain ⟨σZ, hZX, hZY, heval⟩ := hY σY hσYX
        -- `seModel Θ σZ` is a proper subset of `M` (misses `U`) and models the FLP-reduct of `M`!
        have hsub : seModel Θ σZ ⊆ M := by
          rintro a ⟨w, hwX | hwY | hwZ, ⟨rfl, ht⟩ | ⟨rfl, hf⟩⟩
          · exact (hXInM w hwX).1 (by rw [← hZX w hwX, ht])
          · exact (hXInM w hwX).2 (by rw [← hZX w hwX, hf])
          · have hnotX : w ∉ Θ.varsX := fun h ↦ hΘ.disjXY h hwY
            have hdec : decide (ShenEiterAtom.pos w ∈ M) = true := by
              have := hZY w hwY
              simp only [σY, hnotX, ↓reduceIte] at this
              exact this.symm.trans ht
            exact of_decide_eq_true hdec
          · have hnotX : w ∉ Θ.varsX := fun h ↦ hΘ.disjXY h hwY
            have hdec : decide (ShenEiterAtom.pos w ∈ M) = false := by
              have := hZY w hwY
              simp only [σY, hnotX, ↓reduceIte] at this
              exact this.symm.trans hf
            exact (hYsome w hwY).resolve_left (of_decide_eq_false hdec)
          · exact (hZboth w hwZ).1
          · exact (hZboth w hwZ).2
        have hNmod : seModel Θ σZ ∈
            (((shenEiterELP Θ).epistemicReduct (seGuess Θ σX)).flpReduct M).models := by
          have hFull := ((FlpProgram.isAnswerSet_iff _ _).1
            (seModel_isAnswerSet hΘ hZX heval)).1
          rw [ELP.mem_epistemicReduct_flpReduct_models_iff]
          intro r hr _
          exact (ELP.mem_epistemicReduct_models_iff ..).1 hFull r hr
        have hEq : seModel Θ σZ = M := hMmin (seModel Θ σZ) hsub hNmod
        rw [← hEq] at huM
        rcases huM with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h

/-- Proposition 12 (`\label{prop:sheneiter}`, lines 1256–1297, Shen and Eiter 2016), generalized:
for any well-formed `3,∃`-QBF `Θ` (not requiring `Θ.IsRestricted`), there exists an ELP `Π`
(namely `shenEiterELP Θ`) that has a candidate world view iff `Θ` is valid. -/
theorem proposition_sheneiter {Θ : QBF3 V} (hΘ : Θ.WellFormed) :
    ∃ P : ELP (ShenEiterAtom V), P.IsConsistent ↔ Θ.IsValid :=
  ⟨shenEiterELP Θ, shenEiterELP_isConsistent_iff hΘ⟩

/-- Theorem 16 (lines 1369–1374): for any well-formed `3,∃`-QBF `Θ`, let `Π_Θ` be obtained by
applying the Shen–Eiter reduction to the restricted QBF `Θ↑`; then `Θ` is valid iff `Π_Θ` is
consistent. -/
theorem theorem_qbf_to_elp {Θ : QBF3 V} (hΘ : Θ.WellFormed) :
    Θ.IsValid ↔ (shenEiterELP Θ.extend).IsConsistent := by
  rw [← Θ.extend_isValid_iff]
  exact (shenEiterELP_isConsistent_iff (Θ.extend_wellFormed hΘ)).symm

end ShenEiterProof

/-! ### Non-Vacuity Witnesses for Section 4 -/

/-- Concrete valid, non-restricted `3,∃`-QBF: `∃ x ∀ y ∃ z ((x ∨ ¬y) ∧ (¬x ∨ z ∨ ¬y))`. -/
def exValidQBF : QBF3 (Fin 3) where
  varsX := [0]
  varsY := [1]
  varsZ := [2]
  matrix := [[(0, true), (1, false)], [(0, false), (2, true), (1, false)]]

/-- `exValidQBF` is well-formed, non-restricted, valid, and its extension `exValidQBF↑` is
restricted and reduces to a consistent ELP. -/
theorem exValidQBF_witness :
    exValidQBF.WellFormed ∧ ¬ exValidQBF.IsRestricted ∧ exValidQBF.IsValid ∧
      exValidQBF.extend.IsRestricted ∧ (shenEiterELP exValidQBF.extend).IsConsistent := by
  have hwf : exValidQBF.WellFormed := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro a ha hb; simp [exValidQBF] at ha hb; omega
    · intro a ha hb; simp [exValidQBF] at ha hb; omega
    · intro a ha hb; simp [exValidQBF] at ha hb; omega
    · intro v hv
      rw [CNF.mem_vars] at hv
      rcases hv with ⟨c, hc, b, hb⟩
      simp only [exValidQBF, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
         rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [exValidQBF])
  have hnotRes : ¬ exValidQBF.IsRestricted := by
    intro hres
    have h := hres (fun i ↦ i == 1) (by intro y hy; simp [exValidQBF] at hy; simp [hy])
    simp [exValidQBF, CNF.eval, Clause.eval, Literal.eval] at h
  have hval : exValidQBF.IsValid := by
    refine ⟨fun _ ↦ true, fun σY _ ↦ ?_⟩
    refine ⟨fun i ↦ if i = 0 then true else if i = 1 then σY 1 else true, ?_, ?_, ?_⟩
    · intro x hx
      have hx0 : x = 0 := by simpa [exValidQBF] using hx
      subst hx0; rfl
    · intro y hy
      have hy1 : y = 1 := by simpa [exValidQBF] using hy
      subst hy1; rfl
    · simp [exValidQBF, CNF.eval, Clause.eval, Literal.eval]
  exact ⟨hwf, hnotRes, hval, exValidQBF.extend_isRestricted,
    (theorem_qbf_to_elp hwf).1 hval⟩

/-- Concrete invalid `3,∃`-QBF: `∃ x ∀ y ∃ z ((x ∨ y) ∧ (¬x ∨ y))`. -/
def exInvalidQBF : QBF3 (Fin 3) where
  varsX := [0]
  varsY := [1]
  varsZ := [2]
  matrix := [[(0, true), (1, true)], [(0, false), (1, true)]]

/-- `exInvalidQBF` is well-formed, invalid, and reduces to an inconsistent ELP. -/
theorem exInvalidQBF_witness :
    exInvalidQBF.WellFormed ∧ ¬ exInvalidQBF.IsValid ∧
      ¬ (shenEiterELP exInvalidQBF.extend).IsConsistent := by
  have hwf : exInvalidQBF.WellFormed := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro a ha hb; simp [exInvalidQBF] at ha hb; omega
    · intro a ha hb; simp [exInvalidQBF] at ha hb; omega
    · intro a ha hb; simp [exInvalidQBF] at ha hb; omega
    · intro v hv
      rw [CNF.mem_vars] at hv
      rcases hv with ⟨c, hc, b, hb⟩
      simp only [exInvalidQBF, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
         rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [exInvalidQBF])
  have hinval : ¬ exInvalidQBF.IsValid := by
    rintro ⟨σX, hY⟩
    obtain ⟨σZ, _, hZY, heval⟩ := hY (fun i ↦ if i = 0 then σX 0 else false)
      (by
        intro x hx
        have hx0 : x = 0 := by simpa [exInvalidQBF] using hx
        subst hx0; rfl)
    have h1 : σZ 1 = false := by
      simpa [exInvalidQBF] using hZY 1 (by simp [exInvalidQBF])
    simp only [exInvalidQBF, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, h1, Bool.or_false,
      Bool.and_true, Bool.and_eq_true, beq_true, beq_false] at heval
    cases h0 : σZ 0 <;> simp [h0] at heval
  exact ⟨hwf, hinval, fun hc ↦ hinval ((theorem_qbf_to_elp hwf).2 hc)⟩

end Papers.arxiv_2001_01089
