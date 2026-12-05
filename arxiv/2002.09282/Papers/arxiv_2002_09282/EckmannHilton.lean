module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09282.HorizontalComp

/-!
# Object-Logic Eckmann–Hilton Theorem for `Ω²(A, a)`

Formalizes the Eckmann–Hilton theorem inside the deeply embedded intensional MLTT object logic
`IsabelleHoTTSystem` (Section 5, `main.tex:315-327`, Theorem 2.1.6 of the HoTT Book) of Joshua
Chen, *Homotopy Type Theory in Isabelle* (`arXiv:2002.09282`), deriving commutativity of vertical
2-loop composition on `Ω²(A, a)` from `horizPathComp_eq_horizPathComp'` strictly via path
induction (`IdInd`) and calculational chaining, with zero UIP / Axiom K.

## Main definitions

* `Papers.arxiv_2002_09282.omega2`: 2-fold loop space
  `Ω²(A, a) := Id (Id A a a) (refl a) (refl a)`.

## Main results

* `whiskerL_refl_eq_derives`: left whiskering a 2-path by `refl a` equals itself.
* `whiskerR_refl_naturality`: naturality square relating right whiskering by `refl a` and
  `pathCompReflRight`.
* `whiskerR_refl_eq_derives`: right whiskering a 2-loop `α : Ω²(A, a)` by `refl a` equals `α`.
* `eckmannHilton_derives`: UIP-free object-logic derivation of the Eckmann–Hilton theorem
  `α • β = β • α` on `Ω²(A, a)` (`main.tex:318`).
-/

public section

namespace Papers.arxiv_2002_09282

private theorem openBVar_lc' {k : ℕ} {u t : Term} (ht : Term.LocallyClosed t) :
    Term.openBVar k u t = t :=
  Term.openBVar_eq_of_lcAt (Term.lcAt_mono (Nat.zero_le k) ht) u

private theorem unfold_open3' (u v w t : Term) :
    Term.open3 u v w t = Term.openBVar 0 w (Term.openBVar 1 v (Term.openBVar 2 u t)) := rfl

private noncomputable def toDeriv' {Γ : Ctx} {t T : Term} (h : Derives Γ t T) : Deriv Γ t T :=
  Classical.choice h

private theorem ofDeriv' {Γ : Ctx} {t T : Term} (d : Deriv Γ t T) : Derives Γ t T :=
  ⟨d⟩

private theorem deriv_idForm_ty' {Γ : Ctx} {A x y : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (hx : Derives Γ x A) (hy : Derives Γ y A) :
    Derives Γ (.idTy A x y) (.univ i) :=
  ⟨.idForm (toDeriv' hA) (toDeriv' hx) (toDeriv' hy)⟩

private theorem deriv_idIntro_ty' {Γ : Ctx} {A x : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (hx : Derives Γ x A) :
    Derives Γ (.refl A x) (.idTy A x x) :=
  ⟨.idIntro (toDeriv' hA) (toDeriv' hx)⟩

private theorem deriv_conv' {Γ : Ctx} {a A A' : Term} {i : Lvl}
    (ha : Derives Γ a A) (heq : Conv A A') (hA' : Derives Γ A' (.univ i)) :
    Derives Γ a A' :=
  ⟨.conv (toDeriv' ha) heq (toDeriv' hA')⟩

/-- The 2-fold loop space `Ω²(A, a) := Id (Id A a a) (refl A a) (refl A a)` (`main.tex:318`). -/
@[expose] public def omega2 (A a : Term) : Term :=
  .idTy (.idTy A a a) (.refl A a) (.refl A a)

/-- Left whiskering a 2-path `β : Id (Id A a a) q q'` by `refl A a` is propositionally equal
to `β` (derived strictly via `IdInd`). -/
theorem whiskerL_refl_eq_derives {Γ : Ctx} {A a q q' β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (ha : Derives Γ a A)
    (hq : Derives Γ q (.idTy A a a)) (hq' : Derives Γ q' (.idTy A a a))
    (hβ : Derives Γ β (.idTy (.idTy A a a) q q')) :
    ∃ e : Term, Derives Γ e
      (.idTy (.idTy (.idTy A a a) q q') (whiskerL A a a a (.refl A a) q q' β) β) := by
  have hlcA := hA.lc.1; have hlca := ha.lc.1
  have hlcq := hq.lc.1; have hlcq' := hq'.lc.1; have hlcβ := hβ.lc.1
  have hIdaa : Derives Γ (.idTy A a a) (.univ i) := deriv_idForm_ty' hA ha ha
  have hRefl : Derives Γ (.refl A a) (.idTy A a a) := deriv_idIntro_ty' hA ha
  have dIdaa := toDeriv' hIdaa; have dq := toDeriv' hq
  have dq' := toDeriv' hq'; have dβ := toDeriv' hβ
  let mot : Term :=
    .idTy (.idTy (.idTy A a a) (.bvar 2) (.bvar 1))
      (whiskerL A a a a (.refl A a) (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 0)
  let base : Term :=
    .refl (.idTy (.idTy A a a) (.bvar 0) (.bvar 0)) (.refl (.idTy A a a) (.bvar 0))
  have hC : ∀ s, s ∉ (∅ : Finset ℕ) → ∀ t, t ∉ insert s (∅ : Finset ℕ) →
      ∀ δ, δ ∉ insert t (insert s (∅ : Finset ℕ)) →
      Derives ((δ, .idTy (.idTy A a a) (.fvar s) (.fvar t)) ::
          (t, .idTy A a a) :: (s, .idTy A a a) :: Γ)
        (Term.open3 (.fvar s) (.fvar t) (.fvar δ) mot) (.univ i) := by
    intro s _ t _ δ _
    let Γ₃ : Ctx := (δ, .idTy (.idTy A a a) (.fvar s) (.fvar t)) ::
      (t, .idTy A a a) :: (s, .idTy A a a) :: Γ
    have hwk : ∀ u T, Derives Γ u T → Derives Γ₃ u T := fun _ _ h ↦ h.mono fun _ hm ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hs : Derives Γ₃ (.fvar s) (.idTy A a a) := ⟨.var (by simp [Γ₃]) ⟨hlcA, hlca, hlca⟩⟩
    have ht : Derives Γ₃ (.fvar t) (.idTy A a a) := ⟨.var (by simp [Γ₃]) ⟨hlcA, hlca, hlca⟩⟩
    have hδ : Derives Γ₃ (.fvar δ) (.idTy (.idTy A a a) (.fvar s) (.fvar t)) :=
      ⟨.var (by simp [Γ₃]) ⟨⟨hlcA, hlca, hlca⟩, trivial, trivial⟩⟩
    have h2ty := deriv_idForm_ty' (hwk _ _ hIdaa) hs ht
    have hwL0 := derives_whiskerL (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) (hwk _ _ ha)
      (hwk _ _ hRefl) hs ht hδ
    have hwL := deriv_conv' hwL0
      (.congIdTy (.refl _) (pathComp_refl_left hlcA hlca hlca (by trivial))
        (pathComp_refl_left hlcA hlca hlca (by trivial))) h2ty
    have hres := deriv_idForm_ty' h2ty hwL hδ
    simpa [unfold_open3', mot, openBVar_whiskerL hlcA hlca hlca hlca,
      openBVar_lc' hlcA, openBVar_lc' hlca] using hres
  have hd : ∀ s, s ∉ (∅ : Finset ℕ) →
      Derives ((s, .idTy A a a) :: Γ) (Term.open0 (.fvar s) base)
        (Term.open3 (.fvar s) (.fvar s) (.refl (.idTy A a a) (.fvar s)) mot) := by
    intro s _
    let Γ₁ : Ctx := (s, .idTy A a a) :: Γ
    have hwk1 : ∀ u T, Derives Γ u T → Derives Γ₁ u T :=
      fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
    have hs : Derives Γ₁ (.fvar s) (.idTy A a a) := ⟨.var (by simp [Γ₁]) ⟨hlcA, hlca, hlca⟩⟩
    have h2ty := deriv_idForm_ty' (hwk1 _ _ hIdaa) hs hs
    have hrs := deriv_idIntro_ty' (hwk1 _ _ hIdaa) hs
    have hrr := deriv_idIntro_ty' h2ty hrs
    have hwL0 := derives_whiskerL (hwk1 _ _ hA) (hwk1 _ _ ha) (hwk1 _ _ ha) (hwk1 _ _ ha)
      (hwk1 _ _ hRefl) hs hs hrs
    have hwL := deriv_conv' hwL0
      (.congIdTy (.refl _) (pathComp_refl_left hlcA hlca hlca (by trivial))
        (pathComp_refl_left hlcA hlca hlca (by trivial))) h2ty
    have hTarget := deriv_idForm_ty' h2ty hwL hrs
    have hconvL : Conv (whiskerL A a a a (.refl A a) (.fvar s) (.fvar s)
        (.refl (.idTy A a a) (.fvar s))) (.refl (.idTy A a a) (.fvar s)) :=
      .trans (whiskerL_refl hlcA hlca hlca hlca ⟨hlcA, hlca⟩ (by trivial))
        (.congRefl (.refl _) (pathComp_refl_left hlcA hlca hlca (by trivial)))
    have hcast := deriv_conv' hrr (.congIdTy (.refl _) (.symm hconvL) (.refl _)) hTarget
    simpa [unfold_open3', base, mot,
      openBVar_whiskerL hlcA hlca hlca hlca, openBVar_lc' hlcA, openBVar_lc' hlca] using hcast
  have helim := Deriv.idElim ∅ dIdaa
    (fun s hs t ht δ hδ ↦ toDeriv' (hC s hs t ht δ hδ))
    (fun s hs ↦ toDeriv' (hd s hs)) dq dq' dβ
  refine ⟨.idInd (.idTy A a a) mot base q q' β, ?_⟩
  simpa [unfold_open3', mot, openBVar_whiskerL hlcA hlca hlca hlca,
    openBVar_lc' hlcA, openBVar_lc' hlca, openBVar_lc' hlcq, openBVar_lc' hlcq',
    openBVar_lc' hlcβ] using ofDeriv' helim

/-- Naturality of the right-unit law `ru` with respect to right whiskering `α •_r (refl a)`:
`(α •_r refl a) • ru(p') = ru(p) • α` (derived strictly via `IdInd`). -/
theorem whiskerR_refl_naturality {Γ : Ctx} {A a p p' α : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (ha : Derives Γ a A)
    (hp : Derives Γ p (.idTy A a a)) (hp' : Derives Γ p' (.idTy A a a))
    (hα : Derives Γ α (.idTy (.idTy A a a) p p')) :
    ∃ e : Term, Derives Γ e
      (.idTy (.idTy (.idTy A a a) (pathComp A a a a p (.refl A a)) p')
        (pathComp (.idTy A a a) (pathComp A a a a p (.refl A a))
          (pathComp A a a a p' (.refl A a)) p'
          (whiskerR A a a a p p' α (.refl A a)) (pathCompReflRight A a a p'))
        (pathComp (.idTy A a a) (pathComp A a a a p (.refl A a)) p p'
          (pathCompReflRight A a a p) α)) := by
  have hlcA := hA.lc.1; have hlca := ha.lc.1
  have hlcp := hp.lc.1; have hlcp' := hp'.lc.1; have hlcα := hα.lc.1
  have hIdaa : Derives Γ (.idTy A a a) (.univ i) := deriv_idForm_ty' hA ha ha
  have hRefl : Derives Γ (.refl A a) (.idTy A a a) := deriv_idIntro_ty' hA ha
  have hlcIdaa : Term.LocallyClosed (.idTy A a a) := ⟨hlcA, hlca, hlca⟩
  have dIdaa := toDeriv' hIdaa; have dp := toDeriv' hp
  have dp' := toDeriv' hp'; have dα := toDeriv' hα
  have hopenRu : ∀ k u q, Term.openBVar k u (pathCompReflRight A a a q) =
      pathCompReflRight A a a (Term.openBVar k u q) := by
    intro k u q
    rw [openBVar_pathCompReflRight hlcA, openBVar_lc' hlca]
  let mot : Term :=
    .idTy (.idTy (.idTy A a a) (pathComp A a a a (.bvar 2) (.refl A a)) (.bvar 1))
      (pathComp (.idTy A a a) (pathComp A a a a (.bvar 2) (.refl A a))
        (pathComp A a a a (.bvar 1) (.refl A a)) (.bvar 1)
        (whiskerR A a a a (.bvar 2) (.bvar 1) (.bvar 0) (.refl A a))
        (pathCompReflRight A a a (.bvar 1)))
      (pathComp (.idTy A a a) (pathComp A a a a (.bvar 2) (.refl A a)) (.bvar 2) (.bvar 1)
        (pathCompReflRight A a a (.bvar 2)) (.bvar 0))
  let T3 : Term := .idTy (.idTy A a a) (pathComp A a a a (.bvar 3) (.refl A a)) (.bvar 3)
  let T1 : Term := .idTy (.idTy A a a) (pathComp A a a a (.bvar 1) (.refl A a)) (.bvar 1)
  let T0 : Term := .idTy (.idTy A a a) (pathComp A a a a (.bvar 0) (.refl A a)) (.bvar 0)
  let base : Term :=
    .idInd T0 (.idTy T3 (.bvar 1) (.bvar 2)) (.refl T1 (.bvar 0))
      (pathComp (.idTy A a a) (pathComp A a a a (.bvar 0) (.refl A a)) (.bvar 0) (.bvar 0)
        (pathCompReflRight A a a (.bvar 0)) (.refl (.idTy A a a) (.bvar 0)))
      (pathCompReflRight A a a (.bvar 0))
      (pathCompReflRight (.idTy A a a) (pathComp A a a a (.bvar 0) (.refl A a)) (.bvar 0)
        (pathCompReflRight A a a (.bvar 0)))
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ γ, γ ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((γ, .idTy (.idTy A a a) (.fvar u) (.fvar v)) ::
          (v, .idTy A a a) :: (u, .idTy A a a) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar γ) mot) (.univ i) := by
    intro u _ v _ γ _
    let Γ₃ : Ctx := (γ, .idTy (.idTy A a a) (.fvar u) (.fvar v)) ::
      (v, .idTy A a a) :: (u, .idTy A a a) :: Γ
    have hwk : ∀ t T, Derives Γ t T → Derives Γ₃ t T := fun _ _ h ↦ h.mono fun _ hm ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hu : Derives Γ₃ (.fvar u) (.idTy A a a) := ⟨.var (by simp [Γ₃]) hlcIdaa⟩
    have hv : Derives Γ₃ (.fvar v) (.idTy A a a) := ⟨.var (by simp [Γ₃]) hlcIdaa⟩
    have hγ : Derives Γ₃ (.fvar γ) (.idTy (.idTy A a a) (.fvar u) (.fvar v)) :=
      ⟨.var (by simp [Γ₃]) ⟨hlcIdaa, trivial, trivial⟩⟩
    have hur : Derives Γ₃ (pathComp A a a a (.fvar u) (.refl A a)) (.idTy A a a) :=
      derives_pathComp (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) (hwk _ _ ha) hu (hwk _ _ hRefl)
    have hvr : Derives Γ₃ (pathComp A a a a (.fvar v) (.refl A a)) (.idTy A a a) :=
      derives_pathComp (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) (hwk _ _ ha) hv (hwk _ _ hRefl)
    have h2ty := deriv_idForm_ty' (hwk _ _ hIdaa) hur hv
    have hlhs := derives_pathComp (hwk _ _ hIdaa) hur hvr hv
      (derives_whiskerR (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) (hwk _ _ ha)
        hu hv hγ (hwk _ _ hRefl))
      (derives_pathCompReflRight (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) hv)
    have hrhs := derives_pathComp (hwk _ _ hIdaa) hur hu hv
      (derives_pathCompReflRight (hwk _ _ hA) (hwk _ _ ha) (hwk _ _ ha) hu) hγ
    have hres := deriv_idForm_ty' h2ty hlhs hrhs
    simpa [unfold_open3', mot, openBVar_pathComp hlcIdaa, openBVar_pathComp hlcA,
      openBVar_whiskerR hlcA hlca hlca hlca, hopenRu, openBVar_lc' hlcA,
      openBVar_lc' hlca] using hres
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, .idTy A a a) :: Γ) (Term.open0 (.fvar u) base)
        (Term.open3 (.fvar u) (.fvar u) (.refl (.idTy A a a) (.fvar u)) mot) := by
    intro u _
    let Γ₁ : Ctx := (u, .idTy A a a) :: Γ
    have hwk1 : ∀ t T, Derives Γ t T → Derives Γ₁ t T :=
      fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
    have hu : Derives Γ₁ (.fvar u) (.idTy A a a) := ⟨.var (by simp [Γ₁]) hlcIdaa⟩
    have hru := deriv_idIntro_ty' (hwk1 _ _ hIdaa) hu
    have hur : Derives Γ₁ (pathComp A a a a (.fvar u) (.refl A a)) (.idTy A a a) :=
      derives_pathComp (hwk1 _ _ hA) (hwk1 _ _ ha) (hwk1 _ _ ha) (hwk1 _ _ ha) hu (hwk1 _ _ hRefl)
    have hruP : Derives Γ₁ (pathCompReflRight A a a (.fvar u))
        (.idTy (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u)) :=
      derives_pathCompReflRight (hwk1 _ _ hA) (hwk1 _ _ ha) (hwk1 _ _ ha) hu
    have h2ty := deriv_idForm_ty' (hwk1 _ _ hIdaa) hur hu
    have hru2 := derives_pathCompReflRight (hwk1 _ _ hIdaa) hur hu hruP
    have hinv := derives_pathInv h2ty
      (derives_pathComp (hwk1 _ _ hIdaa) hur hu hu hruP hru) hruP hru2
    have hTarget := deriv_idForm_ty' h2ty
      (derives_pathComp (hwk1 _ _ hIdaa) hur hur hu
        (derives_whiskerR (hwk1 _ _ hA) (hwk1 _ _ ha) (hwk1 _ _ ha) (hwk1 _ _ ha)
          hu hu hru (hwk1 _ _ hRefl)) hruP)
      (derives_pathComp (hwk1 _ _ hIdaa) hur hu hu hruP hru)
    have hlcur : Term.LocallyClosed (pathComp A a a a (.fvar u) (.refl A a)) := hur.lc.1
    have hwR := whiskerR_refl (q := .refl A a) hlcA hlca hlca hlca
      (by trivial : Term.LocallyClosed (.fvar u)) ⟨hlcA, hlca⟩
    have hconvL : Conv
        (pathComp (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a))
          (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u)
          (whiskerR A a a a (.fvar u) (.fvar u) (.refl (.idTy A a a) (.fvar u)) (.refl A a))
          (pathCompReflRight A a a (.fvar u)))
        (pathCompReflRight A a a (.fvar u)) := by
      have hc1 : Conv
          (pathComp (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a))
            (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u)
            (whiskerR A a a a (.fvar u) (.fvar u) (.refl (.idTy A a a) (.fvar u)) (.refl A a))
            (pathCompReflRight A a a (.fvar u)))
          (pathComp (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a))
            (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u)
            (.refl (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a)))
            (pathCompReflRight A a a (.fvar u))) :=
        .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) hwR)
          (.refl _)) (.refl _)
      exact .trans hc1 (pathComp_refl_left hlcIdaa hlcur (by trivial) hruP.lc.1)
    have hcast := deriv_conv' hinv (.congIdTy (.refl _) (.symm hconvL) (.refl _)) hTarget
    have hopenBase : Term.open0 (.fvar u) base =
        pathInv (.idTy (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u))
          (pathComp (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u) (.fvar u)
            (pathCompReflRight A a a (.fvar u)) (.refl (.idTy A a a) (.fvar u)))
          (pathCompReflRight A a a (.fvar u))
          (pathCompReflRight (.idTy A a a) (pathComp A a a a (.fvar u) (.refl A a)) (.fvar u)
            (pathCompReflRight A a a (.fvar u))) := by
      simp only [base, T0, T1, T3]
      simp [openBVar_pathComp hlcIdaa, openBVar_pathComp hlcA,
        openBVar_pathCompReflRight hlcIdaa, openBVar_pathCompReflRight hlcA,
        openBVar_lc' hlcA, openBVar_lc' hlca]
      rfl
    rw [hopenBase]
    simpa [unfold_open3', mot, openBVar_pathComp hlcIdaa, openBVar_pathComp hlcA,
      openBVar_whiskerR hlcA hlca hlca hlca, hopenRu, openBVar_lc' hlcA,
      openBVar_lc' hlca] using hcast
  have helim := Deriv.idElim ∅ dIdaa
    (fun u hu v hv γ hγ ↦ toDeriv' (hC u hu v hv γ hγ))
    (fun u hu ↦ toDeriv' (hd u hu)) dp dp' dα
  refine ⟨.idInd (.idTy A a a) mot base p p' α, ?_⟩
  simpa [unfold_open3', mot, openBVar_pathComp hlcIdaa, openBVar_pathComp hlcA,
    openBVar_whiskerR hlcA hlca hlca hlca, hopenRu, openBVar_lc' hlcA, openBVar_lc' hlca,
    openBVar_lc' hlcp, openBVar_lc' hlcp', openBVar_lc' hlcα] using ofDeriv' helim

/-- Right whiskering a 2-loop `α : Ω²(A, a)` by `refl A a` is propositionally equal to `α`. -/
theorem whiskerR_refl_eq_derives {Γ : Ctx} {A a α : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (ha : Derives Γ a A) (hα : Derives Γ α (omega2 A a)) :
    ∃ e : Term, Derives Γ e
      (.idTy (omega2 A a) (whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a)) α) := by
  have hlcA := hA.lc.1; have hlca := ha.lc.1
  have hIdaa : Derives Γ (.idTy A a a) (.univ i) := deriv_idForm_ty' hA ha ha
  have hRefl : Derives Γ (.refl A a) (.idTy A a a) := deriv_idIntro_ty' hA ha
  have hOm2 : Derives Γ (omega2 A a) (.univ i) := deriv_idForm_ty' hIdaa hRefl hRefl
  have hlcIdaa : Term.LocallyClosed (.idTy A a a) := ⟨hlcA, hlca, hlca⟩
  have hlcRefl : Term.LocallyClosed (.refl A a) := ⟨hlcA, hlca⟩
  obtain ⟨eNat, heNat⟩ := whiskerR_refl_naturality hA ha hRefl hRefl hα
  have hpcRefl : Conv (pathComp A a a a (.refl A a) (.refl A a)) (.refl A a) :=
    pathComp_refl_left hlcA hlca hlca hlcRefl
  have hruRefl : Conv (pathCompReflRight A a a (.refl A a)) (.refl (.idTy A a a) (.refl A a)) :=
    pathCompReflRight_refl hlcA hlca
  have hwR0 := derives_whiskerR hA ha ha ha hRefl hRefl hα hRefl
  have hwR : Derives Γ (whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a)) (omega2 A a) :=
    deriv_conv' hwR0 (.congIdTy (.refl _) hpcRefl hpcRefl) hOm2
  have hrr := deriv_idIntro_ty' hIdaa hRefl
  have hStep1 := derives_pathInv hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hwR hrr) hwR
    (derives_pathCompReflRight hIdaa hRefl hRefl hwR)
  have hConvLHS : Conv
      (pathComp (.idTy A a a) (pathComp A a a a (.refl A a) (.refl A a))
        (pathComp A a a a (.refl A a) (.refl A a)) (.refl A a)
        (whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a))
        (pathCompReflRight A a a (.refl A a)))
      (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a)
        (whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a))
        (.refl (.idTy A a a) (.refl A a))) :=
    .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) hpcRefl hpcRefl (.refl _))
      (.refl _)) hruRefl
  have hConvRHS : Conv
      (pathComp (.idTy A a a) (pathComp A a a a (.refl A a) (.refl A a))
        (.refl A a) (.refl A a) (pathCompReflRight A a a (.refl A a)) α) α := by
    have hc1 : Conv
        (pathComp (.idTy A a a) (pathComp A a a a (.refl A a) (.refl A a))
          (.refl A a) (.refl A a) (pathCompReflRight A a a (.refl A a)) α)
        (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a)
          (.refl (.idTy A a a) (.refl A a)) α) :=
      .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) hpcRefl (.refl _) hruRefl)
        (.refl _)) (.refl _)
    exact .trans hc1 (pathComp_refl_left hlcIdaa hlcRefl hlcRefl hα.lc.1)
  have hStep2Ty := deriv_idForm_ty' hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hwR hrr) hα
  have hStep2 : Derives Γ eNat
      (.idTy (omega2 A a)
        (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a)
          (whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a))
          (.refl (.idTy A a a) (.refl A a))) α) :=
    deriv_conv' heNat (.congIdTy (.congIdTy (.refl _) hpcRefl (.refl _)) hConvLHS hConvRHS) hStep2Ty
  exact ⟨_, derives_pathComp hOm2 hwR (derives_pathComp hIdaa hRefl hRefl hRefl hwR hrr) hα
    hStep1 hStep2⟩

/-- **Eckmann–Hilton Theorem for `Ω²(A, a)` (Theorem 2.1.6 of the HoTT Book, `main.tex:318`)**:
Inside the deeply embedded intensional MLTT object logic `IsabelleHoTTSystem` (using strictly path
induction `IdInd` and calculational chaining, with zero UIP / Axiom K), vertical composition of
2-loops `α, β : Ω²(A, a)` is propositionally commutative: `α • β = β • α`. -/
theorem eckmannHilton_derives {Γ : Ctx} {A a α β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (ha : Derives Γ a A)
    (hα : Derives Γ α (omega2 A a)) (hβ : Derives Γ β (omega2 A a)) :
    ∃ e : Term, Derives Γ e
      (.idTy (omega2 A a)
        (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) α β)
        (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) β α)) := by
  have hlcA := hA.lc.1; have hlca := ha.lc.1
  have hIdaa : Derives Γ (.idTy A a a) (.univ i) := deriv_idForm_ty' hA ha ha
  have hRefl : Derives Γ (.refl A a) (.idTy A a a) := deriv_idIntro_ty' hA ha
  have hOm2 : Derives Γ (omega2 A a) (.univ i) := deriv_idForm_ty' hIdaa hRefl hRefl
  have hpcRefl : Conv (pathComp A a a a (.refl A a) (.refl A a)) (.refl A a) :=
    pathComp_refl_left hlcA hlca hlca ⟨hlcA, hlca⟩
  let wRα : Term := whiskerR A a a a (.refl A a) (.refl A a) α (.refl A a)
  let wLβ : Term := whiskerL A a a a (.refl A a) (.refl A a) (.refl A a) β
  have hwRα : Derives Γ wRα (omega2 A a) :=
    deriv_conv' (derives_whiskerR hA ha ha ha hRefl hRefl hα hRefl)
      (.congIdTy (.refl _) hpcRefl hpcRefl) hOm2
  have hwLβ : Derives Γ wLβ (omega2 A a) :=
    deriv_conv' (derives_whiskerL hA ha ha ha hRefl hRefl hRefl hβ)
      (.congIdTy (.refl _) hpcRefl hpcRefl) hOm2
  obtain ⟨eR, heR⟩ := whiskerR_refl_eq_derives hA ha hα
  obtain ⟨eL, heL⟩ := whiskerL_refl_eq_derives hA ha hRefl hRefl hβ
  have heRinv := derives_pathInv hOm2 hwRα hα heR
  have heLinv := derives_pathInv hOm2 hwLβ hβ heL
  -- Calculational steps on `Ω²(A, a)` (`main.tex:291-293, 318-319`):
  -- Step 1: `α • β = wRα • β`
  have s1 := derives_whiskerR hIdaa hRefl hRefl hRefl hα hwRα heRinv hβ
  -- Step 2: `wRα • β = wRα • wLβ`
  have s2 := derives_whiskerL hIdaa hRefl hRefl hRefl hwRα hβ hwLβ heLinv
  -- Step 3: `wRα • wLβ = wLβ • wRα` (via `horizPathComp_eq_horizPathComp'`, Figure 1!)
  have s3Raw := horizPathComp_eq_horizPathComp' hA ha ha ha hRefl hRefl hRefl hRefl hα hβ
  have hConvH1 : Conv
      (horizPathComp A a a a (.refl A a) (.refl A a) (.refl A a) (.refl A a) α β)
      (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) wRα wLβ) :=
    .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) hpcRefl hpcRefl (.refl _))
      hpcRefl) (.refl _)
  have hConvH2 : Conv
      (horizPathComp' A a a a (.refl A a) (.refl A a) (.refl A a) (.refl A a) α β)
      (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) wLβ wRα) :=
    .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) hpcRefl hpcRefl (.refl _))
      hpcRefl) (.refl _)
  have hS3Ty := deriv_idForm_ty' hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hwRα hwLβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwLβ hwRα)
  have s3 := deriv_conv' s3Raw
    (.congIdTy (.congIdTy (.refl _) hpcRefl hpcRefl) hConvH1 hConvH2) hS3Ty
  -- Step 4: `wLβ • wRα = β • wRα`
  have s4 := derives_whiskerR hIdaa hRefl hRefl hRefl hwLβ hβ heL hwRα
  -- Step 5: `β • wRα = β • α`
  have s5 := derives_whiskerL hIdaa hRefl hRefl hRefl hβ hwRα hα heR
  -- Compose the 5-step calculational chain (`main.tex:292, 319`):
  have h12 := derives_pathComp hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hα hβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwRα hβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwRα hwLβ) s1 s2
  have h123 := derives_pathComp hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hα hβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwRα hwLβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwLβ hwRα) h12 s3
  have h1234 := derives_pathComp hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hα hβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hwLβ hwRα)
    (derives_pathComp hIdaa hRefl hRefl hRefl hβ hwRα) h123 s4
  have h12345 := derives_pathComp hOm2
    (derives_pathComp hIdaa hRefl hRefl hRefl hα hβ)
    (derives_pathComp hIdaa hRefl hRefl hRefl hβ hwRα)
    (derives_pathComp hIdaa hRefl hRefl hRefl hβ hα) h1234 s5
  exact ⟨_, h12345⟩

end Papers.arxiv_2002_09282
