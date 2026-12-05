module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05572.PolySemialgebraic
public import Papers.arxiv_2011_05572.PolyStratification

/-!
# Irreducible-Factor Filtration of Polynomial Spaces

This module defines the filtration `polyFactorFilter d n r K ⊆ Poly d n K` by the number of
irreducible factors counted with multiplicity and proves that
`polyFactorFilter d n r K ∪ (Poly d n K)ᶜ` is closed in `PolyLe d n K` and semialgebraic under
the real and complex projector embeddings.
-/

@[expose] public section

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-- Ordered `r`-tuples of positive degrees summing to `d`. -/
abbrev CompTuple (d r : ℕ) : Type :=
  {a : Fin r → ℕ // (∀ i : Fin r, 1 ≤ a i) ∧ ∑ i : Fin r, a i = d}

instance instFintypeCompTuple (d r : ℕ) : Fintype (CompTuple d r) := by
  let emb : CompTuple d r ↪ (Fin r → Fin (d + 1)) :=
    ⟨fun a i ↦ ⟨a.1 i, Nat.lt_succ_of_le (by
      calc a.1 i ≤ ∑ j : Fin r, a.1 j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = d := a.2.2)⟩,
     fun a₁ a₂ h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))⟩
  exact Fintype.ofInjective emb emb.injective

/-- Projective multiplication `(∀ i : Fin r, PolyLe (a i) n K) → PolyLe d n K` for a degree
tuple `a : Fin r → ℕ` with `∑ i, a i = d`. -/
def mulTuple {d n r : ℕ} {K : Type*} [Field K] (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d)
    (f : ∀ i : Fin r, PolyLe (a i) n K) : PolyLe d n K :=
  Projectivization.mk K
    ⟨∏ i : Fin r, (f i).rep.1, by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc (∑ i : Fin r, (f i).rep.1.totalDegree) ≤ ∑ i : Fin r, a i :=
            Finset.sum_le_sum fun i _ ↦ (f i).rep.2
        _ = d := ha⟩
    (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ ↦
      Subtype.coe_ne_coe.mpr (f i).rep_ne_zero)
      (congrArg (Subtype.val : MvPolyLe d n K → MvPolynomial (Fin n) K) h0))

private theorem continuous_finset_sum_local {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_fin_prod_coeff {n r d : ℕ} {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d) (mon : FinMonomLe d n) :
    Continuous fun v : ∀ i : Fin r, {f : MvPolyLe (a i) n K // f ≠ 0} ↦
      mvPolyLeLinearEquiv d n K
        ⟨∏ i : Fin r, (v i).1.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc (∑ i : Fin r, (v i).1.1.totalDegree) ≤ ∑ i : Fin r, a i :=
                Finset.sum_le_sum fun i _ ↦ (v i).1.2
            _ = d := ha⟩ mon := by
  induction r generalizing d with
  | zero => simpa using continuous_const
  | succ r ih =>
    let d' : ℕ := ∑ i : Fin r, a i.succ
    have hd' : a 0 + d' = d := by simpa [d', Fin.sum_univ_succ] using ha
    let e : (∀ i : Fin (r + 1), {f : MvPolyLe (a i) n K // f ≠ 0}) ≃ₜ
        {f : MvPolyLe (a 0) n K // f ≠ 0} ×
          (∀ i : Fin r, {f : MvPolyLe (a i.succ) n K // f ≠ 0}) :=
      { toFun x := (x 0, fun i ↦ x i.succ), invFun p := Fin.cases p.1 p.2,
        left_inv x := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl),
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ),
        continuous_invFun := continuous_pi fun j ↦
          Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
    have hsplit :
        (fun v : ∀ i : Fin (r + 1), {f : MvPolyLe (a i) n K // f ≠ 0} ↦
          mvPolyLeLinearEquiv d n K
            ⟨∏ i : Fin (r + 1), (v i).1.1, by
              refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
              calc (∑ i : Fin (r + 1), (v i).1.1.totalDegree) ≤ ∑ i : Fin (r + 1), a i :=
                    Finset.sum_le_sum fun i _ ↦ (v i).1.2
                _ = d := ha⟩ mon) =
        (fun fg : {f : MvPolyLe (a 0) n K // f ≠ 0} ×
            (∀ i : Fin r, {f : MvPolyLe (a i.succ) n K // f ≠ 0}) ↦
          ∑ pq ∈ Finset.univ (α := FinMonomLe (a 0) n) ×ˢ Finset.univ (α := FinMonomLe d' n),
            if pq.1.1 + pq.2.1 = mon.1 then
              mvPolyLeLinearEquiv (a 0) n K fg.1.1 pq.1 *
                mvPolyLeLinearEquiv d' n K ⟨∏ i : Fin r, (fg.2 i).1.1, by
                  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
                  exact Finset.sum_le_sum fun i _ ↦ (fg.2 i).1.2⟩ pq.2
            else 0) ∘ e := by
      ext v
      dsimp only [Function.comp_apply, e]
      simp only [Fin.prod_univ_succ, mvPolyLeLinearEquiv_apply]
      exact coeff_mul_eq_sum_finMonomLe (v 0).1 ⟨∏ i : Fin r, (v i.succ).1.1, by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        exact Finset.sum_le_sum fun i _ ↦ (v i.succ).1.2⟩ mon.1
    rw [hsplit]
    refine Continuous.comp ?_ e.continuous
    refine continuous_finset_sum_local _ fun pq _ ↦ ?_
    by_cases hpq : pq.1.1 + pq.2.1 = mon.1
    · simp only [hpq, ↓reduceIte]
      exact ((continuous_apply pq.1).comp ((mvPolyLeHomeomorph (a 0) n K).continuous.comp
        (continuous_subtype_val.comp continuous_fst))).mul
        ((ih (fun i ↦ a i.succ) rfl pq.2).comp continuous_snd)
    · simp only [hpq, ↓reduceIte]
      exact continuous_const

private theorem continuous_mulTuple {d n r : ℕ} {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d) :
    Continuous (mulTuple (n := n) (K := K) a ha) := by
  let q : (∀ i : Fin r, {f : MvPolyLe (a i) n K // f ≠ 0}) →
      (∀ i : Fin r, PolyLe (a i) n K) := fun v i ↦ Projectivization.mk' K (v i)
  have hq : IsOpenQuotientMap q := by
    induction r generalizing d with
    | zero =>
      exact IsOpenQuotientMap.of_isOpenMap_isQuotientMap (fun _ _ ↦ isOpen_discrete _)
        ⟨⟨Subsingleton.elim _ _⟩, fun y ↦ ⟨isEmptyElim, funext isEmptyElim⟩⟩
    | succ r ih =>
      let eD : (∀ i : Fin (r + 1), {f : MvPolyLe (a i) n K // f ≠ 0}) ≃ₜ
          {f : MvPolyLe (a 0) n K // f ≠ 0} ×
            (∀ i : Fin r, {f : MvPolyLe (a i.succ) n K // f ≠ 0}) :=
        { toFun x := (x 0, fun i ↦ x i.succ), invFun p := Fin.cases p.1 p.2,
          left_inv x := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
          right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl),
          continuous_toFun :=
            (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ),
          continuous_invFun := continuous_pi fun j ↦
            Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
      let eC : (∀ i : Fin (r + 1), PolyLe (a i) n K) ≃ₜ
          PolyLe (a 0) n K × (∀ i : Fin r, PolyLe (a i.succ) n K) :=
        { toFun x := (x 0, fun i ↦ x i.succ), invFun p := Fin.cases p.1 p.2,
          left_inv x := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
          right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl),
          continuous_toFun :=
            (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ),
          continuous_invFun := continuous_pi fun j ↦
            Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
      have hcomm : eC ∘ q =
          Prod.map (Projectivization.mk' K) (fun v i ↦ Projectivization.mk' K (v i)) ∘ eD := rfl
      have hcomp : IsOpenQuotientMap (eC ∘ q) := by
        rw [hcomm]
        exact (Projectivization.isOpenQuotientMap_mk'.prodMap
          (ih (fun i ↦ a i.succ) rfl)).comp eD.isOpenQuotientMap
      have hgoal : q = eC.symm ∘ (eC ∘ q) := funext fun _ ↦ by simp
      rw [hgoal]
      exact eC.symm.isOpenQuotientMap.comp hcomp
  refine hq.isQuotientMap.continuous_iff.mpr ?_
  have hcomp : (mulTuple (n := n) (K := K) a ha ∘ q) =
      fun v : ∀ i : Fin r, {f : MvPolyLe (a i) n K // f ≠ 0} ↦
        Projectivization.mk K
          ⟨∏ i : Fin r, (v i).1.1, by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc (∑ i : Fin r, (v i).1.1.totalDegree) ≤ ∑ i : Fin r, a i :=
                  Finset.sum_le_sum fun i _ ↦ (v i).1.2
              _ = d := ha⟩
          (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ ↦
            Subtype.coe_ne_coe.mpr (v i).2)
            (congrArg (Subtype.val : MvPolyLe d n K → MvPolynomial (Fin n) K) h0)) := by
    ext v
    simp only [Function.comp_apply, mulTuple, Projectivization.mk_eq_mk_iff']
    choose u hu using fun i : Fin r ↦ Projectivization.exists_smul_eq_mk_rep K (v i).1 (v i).2
    have hprod : (∏ i : Fin r, (Projectivization.mk K (v i).1 (v i).2).rep.1) =
        (∏ i : Fin r, (u i : K)) • (∏ i : Fin r, (v i).1.1) := by
      calc (∏ i : Fin r, (Projectivization.mk K (v i).1 (v i).2).rep.1)
          = ∏ i : Fin r, ((u i : K) • (v i).1.1) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← hu i]; rfl
        _ = (∏ i : Fin r, (u i : K)) • (∏ i : Fin r, (v i).1.1) := by
            simp_rw [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    refine ⟨∏ i : Fin r, u i, Subtype.ext ?_⟩
    dsimp only [q]
    simpa [Projectivization.mk'_eq_mk, Units.smul_def, Units.coe_prod] using hprod.symm
  rw [hcomp]
  refine Projectivization.continuous_mk ?_ _
  rw [continuous_induced_rng]
  exact continuous_pi fun mon ↦ continuous_fin_prod_coeff a ha mon

private theorem mem_range_mulTuple_iff {d n r : ℕ} (hr : 1 ≤ r) {K : Type*} [Field K]
    (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d)
    {h : MvPolyLe d n K} (hh : h ≠ 0) :
    Projectivization.mk K h hh ∈ Set.range (mulTuple (n := n) (K := K) a ha) ↔
      ∃ (f : ∀ i : Fin r, MvPolyLe (a i) n K),
        (∀ i : Fin r, f i ≠ 0) ∧ h.1 = ∏ i : Fin r, (f i).1 := by
  constructor
  · rintro ⟨w, hw⟩
    dsimp only [mulTuple] at hw
    rw [Projectivization.mk_eq_mk_iff] at hw
    obtain ⟨u, hu⟩ := hw
    have hval : u • h.1 = ∏ i : Fin r, (w i).rep.1 := Subtype.ext_iff.mp hu
    have hinv : h.1 = ((u⁻¹ : Kˣ) : K) • ∏ i : Fin r, (w i).rep.1 := by
      simpa [Units.smul_def] using (eq_inv_smul_iff (g := u)).mpr hval
    let i₀ : Fin r := ⟨0, hr⟩
    let f : ∀ i : Fin r, MvPolyLe (a i) n K :=
      fun i ↦ if h : i = i₀ then u⁻¹ • (w i).rep else (w i).rep
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · dsimp only [f]
      split_ifs
      · exact smul_ne_zero (Units.ne_zero u⁻¹) (w i).rep_ne_zero
      · exact (w i).rep_ne_zero
    · rw [hinv, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (w i).rep.1) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (f i).1) (Finset.mem_univ i₀),
        ← smul_mul_assoc]
      have herase : (∏ i ∈ Finset.univ.erase i₀, (f i).1) =
          ∏ i ∈ Finset.univ.erase i₀, (w i).rep.1 := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [f, hne]
      rw [herase]
      simp [f, Units.smul_def]
  · rintro ⟨f, hf, hprod⟩
    refine ⟨fun i ↦ Projectivization.mk K (f i) (hf i), ?_⟩
    dsimp only [mulTuple]
    rw [Projectivization.mk_eq_mk_iff']
    choose u hu using fun i : Fin r ↦ Projectivization.exists_smul_eq_mk_rep K (f i) (hf i)
    have hsmul : (∏ i : Fin r, (Projectivization.mk K (f i) (hf i)).rep.1) =
        (∏ i : Fin r, (u i : K)) • h.1 := by
      rw [hprod]
      calc (∏ i : Fin r, (Projectivization.mk K (f i) (hf i)).rep.1)
          = ∏ i : Fin r, ((u i : K) • (f i).1) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← hu i]; rfl
        _ = (∏ i : Fin r, (u i : K)) • ∏ i : Fin r, (f i).1 := by
            simp_rw [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    refine ⟨∏ i : Fin r, u i, Subtype.ext ?_⟩
    simpa [Units.smul_def, Units.coe_prod] using hsmul.symm

private def tupleProdCoeff {d n r : ℕ} {K : Type*} [CommSemiring K] (a : Fin r → ℕ)
    (u : ∀ i : Fin r, FinMonomLe (a i) n → K) (m : FinMonomLe d n) : K :=
  ∑ α ∈ Fintype.piFinset (fun i : Fin r ↦ (Finset.univ : Finset (FinMonomLe (a i) n))),
    if (∑ i : Fin r, (α i).1) = m.1 then ∏ i : Fin r, u i (α i) else 0

private theorem coeff_finset_prod_eq_tupleProdCoeff {d n r : ℕ} {K : Type*} [CommRing K]
    (a : Fin r → ℕ) (u : ∀ i : Fin r, FinMonomLe (a i) n → K) (m : FinMonomLe d n) :
    (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n K).symm (u i)).1).coeff m.1 =
      tupleProdCoeff a u m := by
  classical
  induction r generalizing d with
  | zero =>
    have huniv : Fintype.piFinset
        (fun i : Fin 0 ↦ (Finset.univ : Finset (FinMonomLe (a i) n))) = {default} := by
      ext α; simp [Subsingleton.elim α default]
    rw [tupleProdCoeff, huniv]
    simp [MvPolynomial.coeff_one]
  | succ r ih =>
    rw [Fin.prod_univ_succ, MvPolynomial.coeff_mul]
    let d' : ℕ := ∑ i : Fin r, a i.succ
    let ePi : (FinMonomLe (a 0) n × ∀ i : Fin r, FinMonomLe (a i.succ) n) ≃
        (∀ i : Fin (r + 1), FinMonomLe (a i) n) :=
      { toFun p := Fin.cases p.1 p.2,
        invFun α := (α 0, fun i ↦ α i.succ),
        left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl),
        right_inv α := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
    have hpi : Fintype.piFinset
        (fun i : Fin (r + 1) ↦ (Finset.univ : Finset (FinMonomLe (a i) n))) =
        Finset.univ := by
      ext α; simp
    rw [tupleProdCoeff, hpi, ← Equiv.sum_comp ePi, Fintype.sum_prod_type]
    have h0_eq : ∀ s : Fin n →₀ ℕ,
        ((mvPolyLeLinearEquiv (a 0) n K).symm (u 0)).1.coeff s =
          ∑ p0 : FinMonomLe (a 0) n, if p0.1 = s then u 0 p0 else 0 := by
      intro s
      rw [coe_mvPolyLeLinearEquiv_symm_apply, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
    have htail_eq : ∀ t : Fin n →₀ ℕ,
        (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i.succ) n K).symm (u i.succ)).1).coeff t =
          ∑ α' : ∀ i : Fin r, FinMonomLe (a i.succ) n,
            if (∑ i : Fin r, (α' i).1) = t then ∏ i : Fin r, u i.succ (α' i) else 0 := by
      intro t
      let mt : FinMonomLe (t.sum fun _ k ↦ k) n := ⟨t, le_rfl⟩
      have h := ih (fun i ↦ a i.succ) (fun i ↦ u i.succ) mt
      simpa [tupleProdCoeff, mt] using h
    calc
      (∑ st ∈ Finset.antidiagonal m.1,
          ((mvPolyLeLinearEquiv (a 0) n K).symm (u 0)).1.coeff st.1 *
            (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i.succ) n K).symm (u i.succ)).1).coeff st.2)
        = ∑ st ∈ Finset.antidiagonal m.1,
            ∑ p0 : FinMonomLe (a 0) n, ∑ α' : ∀ i : Fin r, FinMonomLe (a i.succ) n,
              if p0.1 = st.1 ∧ (∑ i : Fin r, (α' i).1) = st.2 then
                u 0 p0 * ∏ i : Fin r, u i.succ (α' i)
              else 0 := by
          refine Finset.sum_congr rfl fun st _ ↦ ?_
          rw [h0_eq st.1, htail_eq st.2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p0 _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ ↦ ?_
          split_ifs <;> simp_all
      _ = ∑ p0 : FinMonomLe (a 0) n, ∑ α' : ∀ i : Fin r, FinMonomLe (a i.succ) n,
            ∑ st ∈ Finset.antidiagonal m.1,
              if p0.1 = st.1 ∧ (∑ i : Fin r, (α' i).1) = st.2 then
                u 0 p0 * ∏ i : Fin r, u i.succ (α' i)
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p0 _ ↦ Finset.sum_comm
      _ = ∑ p0 : FinMonomLe (a 0) n, ∑ α' : ∀ i : Fin r, FinMonomLe (a i.succ) n,
            if (∑ i : Fin (r + 1), (ePi (p0, α') i).1) = m.1 then
              ∏ i : Fin (r + 1), u i (ePi (p0, α') i)
            else 0 := by
          refine Finset.sum_congr rfl fun p0 _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
          simp only [ePi, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ,
            Fin.cases_zero, Fin.cases_succ]
          by_cases hsum : p0.1 + ∑ i : Fin r, (α' i).1 = m.1
          · rw [Finset.sum_eq_single (p0.1, ∑ i : Fin r, (α' i).1)]
            · simp [hsum]
            · intro st _ hne
              have : ¬ (p0.1 = st.1 ∧ (∑ i : Fin r, (α' i).1) = st.2) := fun ⟨h1, h2⟩ ↦
                hne (Prod.ext h1.symm h2.symm)
              simp [this]
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
          · simp only [hsum, ↓reduceIte]
            refine Finset.sum_eq_zero fun st hst ↦ ?_
            have hst_eq := Finset.mem_antidiagonal.mp hst
            have : ¬ (p0.1 = st.1 ∧ (∑ i : Fin r, (α' i).1) = st.2) := fun ⟨h1, h2⟩ ↦
              hsum (by rw [h1, h2, hst_eq])
            simp [this]

private theorem isSemialgebraic_realProjectorEmbed_range_mulTuple {d n r : ℕ} (hr : 1 ≤ r)
    (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d) :
    TauCeti.IsSemialgebraic
      (realProjectorEmbed d n '' Set.range (mulTuple (n := n) (K := ℝ) a ha)) := by
  classical
  let α := FinMonomLe d n
  let β := Σ i : Fin r, FinMonomLe (a i) n
  let R : α → MvPolynomial (α ⊕ β) ℝ := fun m ↦
    MvPolynomial.X (.inl m) -
      tupleProdCoeff a (fun i p ↦ MvPolynomial.X (.inr ⟨i, p⟩)) m
  let S_joint : Set (α ⊕ β → ℝ) :=
    (⋂ m : α, {x | MvPolynomial.eval x (R m) = 0}) ∩
      (⋂ i : Fin r, ⋃ p : FinMonomLe (a i) n,
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr ⟨i, p⟩)) ≠ 0})
  have hS_joint : TauCeti.IsSemialgebraic S_joint :=
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦
        TauCeti.IsSemialgebraic.iUnion fun _ ↦ TauCeti.isSemialgebraic_eval_ne_zero _)
  let C : Set (α → ℝ) := {w | ∃ uv : β → ℝ, Sum.elim w uv ∈ S_joint}
  have hC : TauCeti.IsSemialgebraic C := hS_joint.setOf_exists_sumElim
  have hC_iff : ∀ w : α → ℝ,
      w ∈ C ↔ ∃ (u : ∀ i : Fin r, FinMonomLe (a i) n → ℝ),
        (∀ i : Fin r, u i ≠ 0) ∧ ∀ m : α, w m = tupleProdCoeff a u m := by
    intro w
    change (∃ uv : β → ℝ, Sum.elim w uv ∈ S_joint) ↔ _
    simp only [S_joint, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      R, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨uv, hR, hne⟩
      refine ⟨fun i p ↦ uv ⟨i, p⟩, fun i ↦ ?_, fun m ↦ ?_⟩
      · obtain ⟨p, hp⟩ := hne i
        exact Function.ne_iff.mpr ⟨p, hp⟩
      · have hm := hR m
        simpa [tupleProdCoeff, apply_ite (MvPolynomial.eval (Sum.elim w uv))] using
          sub_eq_zero.mp hm
    · rintro ⟨u, hu, hw⟩
      refine ⟨fun q : β ↦ u q.1 q.2, fun m ↦ ?_, fun i ↦ ?_⟩
      · simp [tupleProdCoeff, apply_ite (MvPolynomial.eval (Sum.elim w (fun q : β ↦ u q.1 q.2))),
          map_prod, hw m]
      · obtain ⟨p, hp⟩ := Function.ne_iff.mp (hu i)
        exact ⟨p, hp⟩
  refine isSemialgebraic_realProjectorEmbed_image_of_cone hC ?_ ?_
  · intro w hw h0
    obtain ⟨u, hu, hw_eq⟩ := (hC_iff w).mp hw
    have hf0 : ∀ i : Fin r, (mvPolyLeLinearEquiv (a i) n ℝ).symm (u i) ≠ 0 := fun i ↦
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℝ).symm.injective).mpr (hu i)
    have hprod0 : (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Subtype.coe_ne_coe.mpr (hf0 i)
    have hdeg_le :
        (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1).totalDegree ≤ d := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc (∑ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1.totalDegree)
          ≤ ∑ i : Fin r, a i :=
            Finset.sum_le_sum fun i _ ↦ ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).2
        _ = d := ha
    apply hprod0
    ext s
    by_cases hs : s.sum (fun _ k ↦ k) ≤ d
    · have hw0 : w ⟨s, hs⟩ = 0 := by simp [h0]
      rw [hw_eq ⟨s, hs⟩, ← coeff_finset_prod_eq_tupleProdCoeff] at hw0
      simpa using hw0
    · exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
        hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
  · intro w hw
    rw [polyLeEquivProjectivization_symm_mk, mem_range_mulTuple_iff hr a ha, hC_iff]
    constructor
    · rintro ⟨f, hf, hfg⟩
      refine ⟨fun i ↦ mvPolyLeLinearEquiv (a i) n ℝ (f i), fun i ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℝ).injective).mpr (hf i), fun m ↦ ?_⟩
      have hm_coeff : ((mvPolyLeLinearEquiv d n ℝ).symm w).1.coeff m.1 = w m :=
        congr_fun ((mvPolyLeLinearEquiv d n ℝ).apply_symm_apply w) m
      rw [← coeff_finset_prod_eq_tupleProdCoeff]
      have hsimp : (∏ i : Fin r,
          ((mvPolyLeLinearEquiv (a i) n ℝ).symm (mvPolyLeLinearEquiv (a i) n ℝ (f i))).1) =
          ∏ i : Fin r, (f i).1 :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hsimp, ← hfg, hm_coeff]
    · rintro ⟨u, hu, hw_eq⟩
      refine ⟨fun i ↦ (mvPolyLeLinearEquiv (a i) n ℝ).symm (u i), fun i ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℝ).symm.injective).mpr (hu i), ?_⟩
      have hdeg_le :
          (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1).totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc (∑ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1.totalDegree)
            ≤ ∑ i : Fin r, a i :=
              Finset.sum_le_sum fun i _ ↦ ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).2
          _ = d := ha
      ext s
      by_cases hs : s.sum (fun _ k ↦ k) ≤ d
      · have hm_coeff : ((mvPolyLeLinearEquiv d n ℝ).symm w).1.coeff s = w ⟨s, hs⟩ :=
          congr_fun ((mvPolyLeLinearEquiv d n ℝ).apply_symm_apply w) ⟨s, hs⟩
        rw [hm_coeff, hw_eq ⟨s, hs⟩, ← coeff_finset_prod_eq_tupleProdCoeff]
      · have h1 : s ∉ ((mvPolyLeLinearEquiv d n ℝ).symm w).1.support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans ((mvPolyLeLinearEquiv d n ℝ).symm w).2)
        have h2 : s ∉ (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℝ).symm (u i)).1).support :=
          fun hmem ↦ hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
        rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem isSemialgebraic_complexProjectorEmbed_range_mulTuple {d n r : ℕ} (hr : 1 ≤ r)
    (a : Fin r → ℕ) (ha : ∑ i : Fin r, a i = d) :
    TauCeti.IsSemialgebraic
      (complexProjectorEmbed d n '' Set.range (mulTuple (n := n) (K := ℂ) a ha)) := by
  classical
  let α := FinMonomLe d n
  let β := Σ i : Fin r, FinMonomLe (a i) n
  let R : α → MvPolynomial ((α ⊕ β) ⊕ (α ⊕ β)) ℂ := fun m ↦
    MvPolynomial.X (.inl (.inl m)) -
      tupleProdCoeff a (fun i p ↦ MvPolynomial.X (.inl (.inr ⟨i, p⟩))) m
  let fRegroup : (α ⊕ β) ⊕ (α ⊕ β) → (α ⊕ α) ⊕ (β ⊕ β) :=
    Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)
  let S_joint : Set ((α ⊕ α) ⊕ (β ⊕ β) → ℝ) :=
    (⋂ m : α,
      (fun x ↦ x ∘ fRegroup) ⁻¹'
        {z | MvPolynomial.eval
          (Sum.elim (fun k ↦ (z (.inl k) : ℂ) + (z (.inr k) : ℂ) * Complex.I)
            (fun k ↦ star ((z (.inl k) : ℂ) + (z (.inr k) : ℂ) * Complex.I)))
          (R m) = 0}) ∩
      (⋂ i : Fin r, ⋃ p : FinMonomLe (a i) n,
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inl ⟨i, p⟩))) ≠ 0} ∪
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inr ⟨i, p⟩))) ≠ 0})
  have hS_joint : TauCeti.IsSemialgebraic S_joint :=
    (TauCeti.IsSemialgebraic.iInter fun m ↦
      (TauCeti.isSemialgebraic_setOf_eval_sumElim_star_eq_zero (R m)).preimage_comp fRegroup).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦
        TauCeti.IsSemialgebraic.iUnion fun _ ↦
          (TauCeti.isSemialgebraic_eval_ne_zero _).union (TauCeti.isSemialgebraic_eval_ne_zero _))
  let C_real : Set (α ⊕ α → ℝ) := {x | ∃ y : β ⊕ β → ℝ, Sum.elim x y ∈ S_joint}
  have hC_real : TauCeti.IsSemialgebraic C_real := hS_joint.setOf_exists_sumElim
  let C : Set (α → ℂ) := TauCeti.complexToRealPi α ⁻¹' C_real
  have hC : TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi α).symm ⁻¹' C) := by
    convert hC_real using 1
    ext x; simp [C]
  have hC_iff : ∀ w : α → ℂ,
      w ∈ C ↔ ∃ (u : ∀ i : Fin r, FinMonomLe (a i) n → ℂ),
        (∀ i : Fin r, u i ≠ 0) ∧ ∀ m : α, w m = tupleProdCoeff a u m := by
    intro w
    let xw : α ⊕ α → ℝ := TauCeti.complexToRealPi α w
    change (∃ y : β ⊕ β → ℝ, Sum.elim xw y ∈ S_joint) ↔ _
    constructor
    · rintro ⟨y, hy⟩
      let uv : β → ℂ := (TauCeti.complexToRealPi β).symm y
      have hconv : ∀ m : α,
          MvPolynomial.eval
            (Sum.elim (Sum.elim w uv) fun t ↦ star (Sum.elim w uv t)) (R m) = 0 := by
        intro m
        have hm := Set.mem_iInter.mp hy.1 m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hm
        convert hm using 1
        refine congr_arg (MvPolynomial.eval · (R m)) ?_
        ext t
        rcases t with (k | q) | (k | q)
        · simp [fRegroup, xw]
        · simp [fRegroup, uv, TauCeti.complexToRealPi_symm_apply]
        · simp only [fRegroup, Sum.elim_inr, Sum.map_inl, Function.comp_apply, xw]
          exact Complex.ext (by simp) (by simp)
        · simp only [fRegroup, Sum.elim_inr, Sum.map_inr, Function.comp_apply,
            TauCeti.complexToRealPi_symm_apply, uv]
          exact Complex.ext (by simp) (by simp)
      refine ⟨fun i p ↦ uv ⟨i, p⟩, fun i ↦ ?_, fun m ↦ ?_⟩
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hy.2 i)
        refine Function.ne_iff.mpr ⟨p, fun hp0 ↦ ?_⟩
        rcases hp with hre | him
        · exact hre
            (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using congrArg Complex.re hp0)
        · exact him
            (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using congrArg Complex.im hp0)
      · have hm := hconv m
        simp only [R, map_sub, MvPolynomial.eval_X, Sum.elim_inl] at hm
        simpa [tupleProdCoeff, apply_ite (MvPolynomial.eval _)] using sub_eq_zero.mp hm
    · rintro ⟨u, hu, hw⟩
      let uv : β → ℂ := fun q ↦ u q.1 q.2
      refine ⟨TauCeti.complexToRealPi β uv, ?_, ?_⟩
      · rw [Set.mem_iInter]
        intro m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hconv : MvPolynomial.eval
            (Sum.elim (Sum.elim w uv) fun t ↦ star (Sum.elim w uv t)) (R m) = 0 := by
          simp [R, tupleProdCoeff, uv, apply_ite (MvPolynomial.eval _), map_prod, hw m]
        convert hconv using 1
        refine congr_arg (MvPolynomial.eval · (R m)) ?_
        ext t
        rcases t with (k | q) | (k | q)
        · simp [fRegroup, xw]
        · simp [fRegroup]
        · simp only [fRegroup, Sum.elim_inr, Sum.map_inl, Function.comp_apply, xw]
          exact Complex.ext (by simp) (by simp)
        · simp only [fRegroup, Sum.elim_inr, Sum.map_inr, Function.comp_apply]
          exact Complex.ext (by simp) (by simp)
      · rw [Set.mem_iInter]
        intro i
        rw [Set.mem_iUnion]
        obtain ⟨p, hp⟩ := Function.ne_iff.mp (hu i)
        refine ⟨p, ?_⟩
        by_cases hre : (u i p).re = 0
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr,
            TauCeti.complexToRealPi_apply, uv]
          intro him
          exact hp (Complex.ext hre him)
        · refine Or.inl ?_
          simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr,
            TauCeti.complexToRealPi_apply, uv]
          exact hre
  refine isSemialgebraic_complexProjectorEmbed_image_of_cone hC ?_ ?_
  · intro w hw h0
    obtain ⟨u, hu, hw_eq⟩ := (hC_iff w).mp hw
    have hf0 : ∀ i : Fin r, (mvPolyLeLinearEquiv (a i) n ℂ).symm (u i) ≠ 0 := fun i ↦
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℂ).symm.injective).mpr (hu i)
    have hprod0 : (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Subtype.coe_ne_coe.mpr (hf0 i)
    have hdeg_le :
        (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1).totalDegree ≤ d := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc (∑ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1.totalDegree)
          ≤ ∑ i : Fin r, a i :=
            Finset.sum_le_sum fun i _ ↦ ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).2
        _ = d := ha
    apply hprod0
    ext s
    by_cases hs : s.sum (fun _ k ↦ k) ≤ d
    · have hw0 : w ⟨s, hs⟩ = 0 := by simp [h0]
      rw [hw_eq ⟨s, hs⟩, ← coeff_finset_prod_eq_tupleProdCoeff] at hw0
      simpa using hw0
    · exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
        hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
  · intro w hw
    rw [polyLeEquivProjectivization_symm_mk, mem_range_mulTuple_iff hr a ha, hC_iff]
    constructor
    · rintro ⟨f, hf, hfg⟩
      refine ⟨fun i ↦ mvPolyLeLinearEquiv (a i) n ℂ (f i), fun i ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℂ).injective).mpr (hf i), fun m ↦ ?_⟩
      have hm_coeff : ((mvPolyLeLinearEquiv d n ℂ).symm w).1.coeff m.1 = w m :=
        congr_fun ((mvPolyLeLinearEquiv d n ℂ).apply_symm_apply w) m
      rw [← coeff_finset_prod_eq_tupleProdCoeff]
      have hsimp : (∏ i : Fin r,
          ((mvPolyLeLinearEquiv (a i) n ℂ).symm (mvPolyLeLinearEquiv (a i) n ℂ (f i))).1) =
          ∏ i : Fin r, (f i).1 :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hsimp, ← hfg, hm_coeff]
    · rintro ⟨u, hu, hw_eq⟩
      refine ⟨fun i ↦ (mvPolyLeLinearEquiv (a i) n ℂ).symm (u i), fun i ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv (a i) n ℂ).symm.injective).mpr (hu i), ?_⟩
      have hdeg_le :
          (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1).totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc (∑ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1.totalDegree)
            ≤ ∑ i : Fin r, a i :=
              Finset.sum_le_sum fun i _ ↦ ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).2
          _ = d := ha
      ext s
      by_cases hs : s.sum (fun _ k ↦ k) ≤ d
      · have hm_coeff : ((mvPolyLeLinearEquiv d n ℂ).symm w).1.coeff s = w ⟨s, hs⟩ :=
          congr_fun ((mvPolyLeLinearEquiv d n ℂ).apply_symm_apply w) ⟨s, hs⟩
        rw [hm_coeff, hw_eq ⟨s, hs⟩, ← coeff_finset_prod_eq_tupleProdCoeff]
      · have h1 : s ∉ ((mvPolyLeLinearEquiv d n ℂ).symm w).1.support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans ((mvPolyLeLinearEquiv d n ℂ).symm w).2)
        have h2 : s ∉ (∏ i : Fin r, ((mvPolyLeLinearEquiv (a i) n ℂ).symm (u i)).1).support :=
          fun hmem ↦ hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
        rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

/-- Subset of `Poly d n K` consisting of monic degree-`d` polynomials with at least `r`
irreducible factors counted with multiplicity. -/
def polyFactorFilter (d n r : ℕ) (K : Type*) [Field K] : Set (PolyLe d n K) :=
  {p ∈ Poly d n K | r ≤ (factorDegrees p.rep.1).card}

@[simp]
theorem mem_polyFactorFilter_iff {d n r : ℕ} {K : Type*} [Field K] {p : PolyLe d n K} :
    p ∈ polyFactorFilter d n r K ↔ p ∈ Poly d n K ∧ r ≤ (factorDegrees p.rep.1).card :=
  Iff.rfl

theorem polyFactorFilter_union_compl_eq {d : ℕ} (_hd : 1 ≤ d) (n : ℕ)
    {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K] :
    polyFactorFilter d n r K ∪ (Poly d n K)ᶜ =
      (Poly d n K)ᶜ ∪ ⋃ a : CompTuple d r, Set.range (mulTuple (n := n) (K := K) a.1 a.2.2) := by
  classical
  ext p
  simp only [polyFactorFilter, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_iUnion, Set.mem_range]
  by_cases hp : p ∈ Poly d n K
  · simp only [hp, true_and, not_true_eq_false, false_or, or_false]
    refine ⟨fun hcard ↦ ?_, ?_⟩
    · have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
      let F : Multiset (MvPolynomial (Fin n) K) := UniqueFactorizationMonoid.factors p.rep.1
      have hrF : r ≤ F.card := by simpa [F, factorDegrees_def] using hcard
      let L : List (MvPolynomial (Fin n) K) := F.toList
      have hLlen : L.length = F.card := Multiset.length_toList F
      let g : Fin F.card → MvPolynomial (Fin n) K := fun k ↦ L[k.1]'(by omega)
      have hg_mem : ∀ k : Fin F.card, g k ∈ F := fun k ↦
        Multiset.mem_toList.mp (List.getElem_mem _)
      have hg_irr : ∀ k : Fin F.card, Irreducible (g k) := fun k ↦
        UniqueFactorizationMonoid.irreducible_of_factor _ (hg_mem k)
      have hg0 : ∀ k : Fin F.card, g k ≠ 0 := fun k ↦ (hg_irr k).ne_zero
      have hg_deg : ∀ k : Fin F.card, 1 ≤ (g k).totalDegree := fun k ↦
        one_le_totalDegree_of_not_isUnit (hg0 k) (hg_irr k).not_isUnit
      have hprod_g : (∏ k : Fin F.card, g k) = F.prod := by
        have hlist : List.ofFn g = L := List.ext_getElem (by simp [hLlen]) fun i h1 h2 ↦ by
          simp [g]
        rw [← Fin.prod_ofFn, hlist, Multiset.prod_toList]
      have hassoc : Associated (∏ k : Fin F.card, g k) p.rep.1 :=
        hprod_g ▸ UniqueFactorizationMonoid.factors_prod hp0
      have hsum_deg : (∑ k : Fin F.card, (g k).totalDegree) = d := by
        rw [← totalDegree_finset_prod_of_isDomain Finset.univ fun k _ ↦ hg0 k,
          totalDegree_eq_of_associated hassoc, hp]
      let bucket : Fin F.card → Fin r := fun k ↦ ⟨min k.1 (r - 1), by omega⟩
      let S_i : Fin r → Finset (Fin F.card) :=
        fun i ↦ Finset.univ.filter (fun k : Fin F.card ↦ bucket k = i)
      let h : Fin r → MvPolynomial (Fin n) K := fun i ↦ ∏ k ∈ S_i i, g k
      have hh0 : ∀ i : Fin r, h i ≠ 0 := fun i ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hg0 k
      let a : Fin r → ℕ := fun i ↦ (h i).totalDegree
      have hdeg_i : ∀ i : Fin r, a i = ∑ k ∈ S_i i, (g k).totalDegree :=
        fun i ↦ totalDegree_finset_prod_of_isDomain (S_i i) fun k _ ↦ hg0 k
      have ha_pos : ∀ i : Fin r, 1 ≤ a i := fun i ↦ by
        let k₀ : Fin F.card := ⟨i.1, by omega⟩
        have hk₀ : k₀ ∈ S_i i := by
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and, bucket, k₀, Fin.ext_iff]
          omega
        rw [hdeg_i i]
        exact le_trans (hg_deg k₀)
          (Finset.single_le_sum (f := fun k : Fin F.card ↦ (g k).totalDegree)
            (fun _ _ ↦ Nat.zero_le _) hk₀)
      have ha_sum : (∑ i : Fin r, a i) = d := by
        simp_rw [hdeg_i]
        rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (g := bucket) (fun _ _ ↦ Finset.mem_univ _)]
        exact hsum_deg
      have hprod_fib : (∏ i : Fin r, h i) = ∏ k : Fin F.card, g k :=
        Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
          (g := bucket) (fun _ _ ↦ Finset.mem_univ _) g
      obtain ⟨u, hu⟩ := associated_iff_exists_units_smul.mp hassoc
      let i₀ : Fin r := ⟨0, hr⟩
      let h' : Fin r → MvPolynomial (Fin n) K :=
        fun i ↦ if i = i₀ then (u : K) • h i else h i
      have hh'0 : ∀ i : Fin r, h' i ≠ 0 := fun i ↦ by
        dsimp only [h']
        split_ifs
        · exact smul_ne_zero u.ne_zero (hh0 i)
        · exact hh0 i
      have ha' : ∀ i : Fin r, (h' i).totalDegree = a i := fun i ↦ by
        dsimp only [h', a]
        split_ifs
        · exact totalDegree_units_smul_eq u (h i)
        · rfl
      let ac : CompTuple d r := ⟨a, ha_pos, ha_sum⟩
      refine ⟨ac,
        fun i ↦ Projectivization.mk K (⟨h' i, (ha' i).le⟩ : MvPolyLe (ac.1 i) n K)
          (Subtype.coe_ne_coe.mp (hh'0 i)), ?_⟩
      have hmk : Projectivization.mk K p.rep p.rep_ne_zero = p := Projectivization.mk_rep p
      rw [← hmk]
      dsimp only [mulTuple]
      rw [Projectivization.mk_eq_mk_iff']
      choose v hv using fun i : Fin r ↦
        Projectivization.exists_smul_eq_mk_rep K
          (⟨h' i, (ha' i).le⟩ : MvPolyLe (ac.1 i) n K) (Subtype.coe_ne_coe.mp (hh'0 i))
      refine ⟨∏ i : Fin r, v i, Subtype.ext ?_⟩
      have hprod_rep : (∏ i : Fin r,
          (Projectivization.mk K (⟨h' i, (ha' i).le⟩ : MvPolyLe (ac.1 i) n K)
            (Subtype.coe_ne_coe.mp (hh'0 i))).rep.1) =
          (∏ i : Fin r, (v i : K)) • (∏ i : Fin r, h' i) := by
        calc (∏ i : Fin r,
              (Projectivization.mk K (⟨h' i, (ha' i).le⟩ : MvPolyLe (ac.1 i) n K)
                (Subtype.coe_ne_coe.mp (hh'0 i))).rep.1)
            = ∏ i : Fin r, ((v i : K) • h' i) :=
              Finset.prod_congr rfl fun i _ ↦ by rw [← hv i]; rfl
          _ = (∏ i : Fin r, (v i : K)) • ∏ i : Fin r, h' i := by
              simp_rw [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
      have hprod_h' : (∏ i : Fin r, h' i) = p.rep.1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have herase : (∏ i ∈ Finset.univ.erase i₀, h' i) =
            ∏ i ∈ Finset.univ.erase i₀, h i := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [h', hne]
        rw [herase, show h' i₀ = (u : K) • h i₀ by simp [h'], smul_mul_assoc,
          Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hprod_fib, hu]
      simpa [Units.smul_def, Units.coe_prod, hprod_h'] using hprod_rep.symm
    · rintro ⟨a, w, hw⟩
      have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
      have hmk : Projectivization.mk K p.rep p.rep_ne_zero = p := Projectivization.mk_rep p
      have hw_mem : Projectivization.mk K p.rep p.rep_ne_zero ∈
          Set.range (mulTuple (n := n) (K := K) a.1 a.2.2) := ⟨w, hw.trans hmk.symm⟩
      rw [mem_range_mulTuple_iff hr a.1 a.2.2] at hw_mem
      obtain ⟨f, hf, hprod⟩ := hw_mem
      have hf0 : ∀ i : Fin r, (f i).1 ≠ 0 := fun i ↦ Subtype.coe_ne_coe.mpr (hf i)
      have hsum_deg : (∑ i : Fin r, (f i).1.totalDegree) = ∑ i : Fin r, a.1 i := by
        rw [← totalDegree_finset_prod_of_isDomain Finset.univ fun i _ ↦ hf0 i, ← hprod, hp, a.2.2]
      have hdeg_eq : ∀ i : Fin r, (f i).1.totalDegree = a.1 i := by
        intro i
        by_contra hne
        have hlt : (f i).1.totalDegree < a.1 i := lt_of_le_of_ne (f i).2 hne
        have hsum_lt := Finset.sum_lt_sum (f := fun j : Fin r ↦ (f j).1.totalDegree) (g := a.1)
          (fun j _ ↦ (f j).2) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      have hcard_ge : ∀ i : Fin r, 1 ≤ (factorDegrees (f i).1).card := fun i ↦ by
        have hdeg_pos : 1 ≤ (f i).1.totalDegree := by rw [hdeg_eq i]; exact a.2.1 i
        have hnot_unit : ¬ IsUnit (f i).1 := fun hu ↦ by
          have h0 := totalDegree_eq_zero_of_isUnit hu; omega
        have hfac_ne : UniqueFactorizationMonoid.factors (f i).1 ≠ 0 := by
          intro h0
          have hassoc1 := UniqueFactorizationMonoid.factors_prod (hf0 i)
          rw [h0, Multiset.prod_zero] at hassoc1
          exact hnot_unit (associated_one_iff_isUnit.mp hassoc1.symm)
        rw [factorDegrees_def, Multiset.card_map]
        exact Multiset.card_pos.mpr hfac_ne
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ i : Fin r, (factorDegrees (f i).1).card :=
            Finset.sum_le_sum fun i _ ↦ hcard_ge i
        _ = (∑ i : Fin r, factorDegrees (f i).1).card := by simp [Multiset.card_sum]
        _ = (factorDegrees p.rep.1).card := by
            rw [← factorDegrees_finset_prod Finset.univ fun i _ ↦ hf0 i, ← hprod]
  · simp [hp]

theorem isClosed_polyFactorFilter_union_compl {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] :
    IsClosed (polyFactorFilter d n r K ∪ (Poly d n K)ᶜ) := by
  rw [polyFactorFilter_union_compl_eq hd n hr K]
  refine (isClosed_compl_iff.mpr (isOpen_poly d n K)).union (isClosed_iUnion_of_finite fun a ↦ ?_)
  have hcomp_i : ∀ i : Fin r, CompactSpace (PolyLe (a.1 i) n K) := fun i ↦
    compactSpace_polyLe_of_le (by
      calc a.1 i ≤ ∑ j : Fin r, a.1 j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = d := a.2.2) n K
  exact (isCompact_range (continuous_mulTuple a.1 a.2.2)).isClosed

theorem isSemialgebraic_realProjectorEmbed_polyFactorFilter_union_compl
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    TauCeti.IsSemialgebraic
      (realProjectorEmbed d n '' (polyFactorFilter d n r ℝ ∪ (Poly d n ℝ)ᶜ)) := by
  rw [polyFactorFilter_union_compl_eq hd n hr ℝ, Set.image_union, Set.image_iUnion]
  have hcompl_sa : TauCeti.IsSemialgebraic (realProjectorEmbed d n '' (Poly d n ℝ)ᶜ) := by
    have heq : realProjectorEmbed d n '' (Poly d n ℝ)ᶜ =
        Set.range (realProjectorEmbed d n) \ (realProjectorEmbed d n '' Poly d n ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_realProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
    rw [heq]
    exact (isSemialgebraic_range_realProjectorEmbed d n).sdiff
      (isSemialgebraic_realProjectorEmbed_poly d n)
  exact hcompl_sa.union (TauCeti.IsSemialgebraic.iUnion fun a ↦
    isSemialgebraic_realProjectorEmbed_range_mulTuple hr a.1 a.2.2)

theorem isSemialgebraic_complexProjectorEmbed_polyFactorFilter_union_compl
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    TauCeti.IsSemialgebraic
      (complexProjectorEmbed d n '' (polyFactorFilter d n r ℂ ∪ (Poly d n ℂ)ᶜ)) := by
  rw [polyFactorFilter_union_compl_eq hd n hr ℂ, Set.image_union, Set.image_iUnion]
  have hcompl_sa : TauCeti.IsSemialgebraic (complexProjectorEmbed d n '' (Poly d n ℂ)ᶜ) := by
    have heq : complexProjectorEmbed d n '' (Poly d n ℂ)ᶜ =
        Set.range (complexProjectorEmbed d n) \ (complexProjectorEmbed d n '' Poly d n ℂ) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_complexProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
    rw [heq]
    exact (isSemialgebraic_range_complexProjectorEmbed d n).sdiff
      (isSemialgebraic_complexProjectorEmbed_poly d n)
  exact hcompl_sa.union (TauCeti.IsSemialgebraic.iUnion fun a ↦
    isSemialgebraic_complexProjectorEmbed_range_mulTuple hr a.1 a.2.2)

theorem polyFactorFilter_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type*) [Field K] :
    polyFactorFilter d n 1 K = Poly d n K := by
  ext p
  simp only [polyFactorFilter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hp
  have hdeg_p : p.rep.1.totalDegree = d := hp
  have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
  have hnot_unit : ¬ IsUnit p.rep.1 := fun hu ↦ by
    have h0 := totalDegree_eq_zero_of_isUnit hu; omega
  have hfac_ne : UniqueFactorizationMonoid.factors p.rep.1 ≠ 0 := by
    intro h0
    have hassoc1 := UniqueFactorizationMonoid.factors_prod hp0
    rw [h0, Multiset.prod_zero] at hassoc1
    exact hnot_unit (associated_one_iff_isUnit.mp hassoc1.symm)
  rw [factorDegrees_def, Multiset.card_map]
  exact Multiset.card_pos.mpr hfac_ne

theorem polyFactorFilter_succ_top (d n : ℕ) (K : Type*) [Field K] :
    polyFactorFilter d n (d + 1) K = ∅ := by
  ext p
  simp only [polyFactorFilter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hcard
  have hdeg_p : p.rep.1.totalDegree = d := hp
  have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
  have hpos : ∀ m ∈ factorDegrees p.rep.1, 1 ≤ m := by
    intro m hm
    rw [factorDegrees_def, Multiset.mem_map] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    have hq_irr := UniqueFactorizationMonoid.irreducible_of_factor q hq
    exact one_le_totalDegree_of_not_isUnit hq_irr.ne_zero hq_irr.not_isUnit
  have hsum : (factorDegrees p.rep.1).sum = d := by
    rw [factorDegrees_def, ← totalDegree_multiset_prod_of_isDomain (fun q hq ↦
        (UniqueFactorizationMonoid.irreducible_of_factor q hq).ne_zero),
      totalDegree_eq_of_associated (UniqueFactorizationMonoid.factors_prod hp0), hp]
  have hle : (factorDegrees p.rep.1).card ≤ (factorDegrees p.rep.1).sum := by
    calc (factorDegrees p.rep.1).card = ((factorDegrees p.rep.1).map fun _ ↦ 1).sum := by simp
      _ ≤ (factorDegrees p.rep.1).sum :=
          Multiset.sum_map_le_sum (f := fun _ : ℕ ↦ (1 : ℕ)) hpos
  omega

end Papers.arxiv_2011_05572
