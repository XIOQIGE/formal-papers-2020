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
public import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3 (Part IIId): Six-Point Metrizability and Global Compatibility Equivalence

Completes the gluing machinery supporting Claims 2–3 and Theorem
(`manuscript.tex:380-595`) of Prieto-Martínez (`arXiv:2011.12152v3`) under standard Lean axioms:

1. **Six-point metrizability (`exists_metric_fin6`)**: Claim 2 (`manuscript.tex:531-547`) — any
   injective 6-point configuration in a Euclidean angle space satisfying
   `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability` admits a
   Euclidean-compatible metric.
2. **Global compatibility (`satisfiesGlobalCompatibilityI_of_ec`,
   `satisfiesGlobalCompatibilityI_iff_II`)**: derives `SatisfiesGlobalCompatibilityI` and proves
   `(i) ↔ (ii)` in any Euclidean angle space satisfying `SatisfiesSecondAxiomOfCollinearity` and
   `SatisfiesTetragonMetrizability`.
3. **Non-degenerate polygon metrizability (`exists_metric_of_nonDegeneratePolygon`)**: proves
   Euclidean-compatible metrizability for every non-degenerate `n`-gon (`n ≥ 3`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

section Fin6AndEquivalence

private lemma fin6_exists_succAbove_eq {w x : Fin 6} (hx : x ≠ w) :
    ∃ j : Fin 5, w.succAbove j = x := by
  fin_cases w <;> fin_cases x <;>
    first | exact absurd rfl hx | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ |
      exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩

private lemma fin4_to_fin5_of_mem {w : Fin 6} {z : Fin 4 → Fin 6} (hz : Function.Injective z)
    (hnot : ∀ i : Fin 4, z i ≠ w) :
    ∃ (f : Fin 4 → Fin 5), Function.Injective f ∧ w.succAbove ∘ f = z := by
  have ex_pre : ∀ i : Fin 4, ∃ j : Fin 5, w.succAbove j = z i :=
    fun i ↦ fin6_exists_succAbove_eq (hnot i)
  refine ⟨fun i ↦ Classical.choose (ex_pre i), ?_, ?_⟩
  · intro i j hij
    have h1 := Classical.choose_spec (ex_pre i)
    have h2 := Classical.choose_spec (ex_pre j)
    exact hz (h1.symm.trans ((congrArg w.succAbove hij).trans h2))
  · funext i; exact Classical.choose_spec (ex_pre i)

private lemma glue_fin6_four_facets {T : Metric.AngleSpace (Fin 6)}
    (heuc : T.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity T)
    (hmet : SatisfiesTetragonMetrizability T)
    (w : Fin 4 → Fin 6) (hw : Function.Injective w)
    (p q : Fin 6) (hpq : p ≠ q) (hp_not : ∀ k : Fin 4, p ≠ w k) (hq_not : ∀ k : Fin 4, q ≠ w k)
    (hfacet : ∀ k : Fin 4, ∃ m : MetricSpace (Fin 5),
      (T.pullback (w k).succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric m)
    (hoverlap : ∀ k l : Fin 4, k ≠ l →
      ∃ a b c : Fin 6, a ≠ w k ∧ a ≠ w l ∧ b ≠ w k ∧ b ≠ w l ∧ c ≠ w k ∧ c ≠ w l ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ T.Collinear a b c) :
    ∃ m : MetricSpace (Fin 6), T.IsEuclideanCompatibleMetric m := by
  have norm_facet : ∀ k : Fin 4, ∃ m : MetricSpace (Fin 5),
      (T.pullback (w k).succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric m ∧
      @dist (Fin 5) m.toDist (Classical.choose (fin6_exists_succAbove_eq (hp_not k)))
        (Classical.choose (fin6_exists_succAbove_eq (hq_not k))) = 1 := by
    intro k
    let ip := Classical.choose (fin6_exists_succAbove_eq (hp_not k))
    let iq := Classical.choose (fin6_exists_succAbove_eq (hq_not k))
    have hip_eq : (w k).succAbove ip = p :=
      Classical.choose_spec (fin6_exists_succAbove_eq (hp_not k))
    have hiq_eq : (w k).succAbove iq = q :=
      Classical.choose_spec (fin6_exists_succAbove_eq (hq_not k))
    have hpq_idx : ip ≠ iq :=
      fun h ↦ hpq (hip_eq.symm.trans ((congrArg (w k).succAbove h).trans hiq_eq))
    exact pullback_metric_unit_edge Fin.succAbove_right_injective (hfacet k) ip iq hpq_idx
  let mF : Fin 4 → MetricSpace (Fin 5) := fun k ↦ Classical.choose (norm_facet k)
  have hmF : ∀ k : Fin 4,
      (T.pullback (w k).succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric
        (mF k) :=
    fun k ↦ (Classical.choose_spec (norm_facet k)).1
  have hmF_pq : ∀ k : Fin 4,
      @dist (Fin 5) (mF k).toDist
        (Classical.choose (fin6_exists_succAbove_eq (hp_not k)))
        (Classical.choose (fin6_exists_succAbove_eq (hq_not k))) = 1 :=
    fun k ↦ (Classical.choose_spec (norm_facet k)).2
  have overlap_agree : ∀ k l : Fin 4, ∀ i j : Fin 6,
      i ≠ w k → i ≠ w l → j ≠ w k → j ≠ w l →
      ∀ (ik jk il jl : Fin 5),
        (w k).succAbove ik = i → (w k).succAbove jk = j →
        (w l).succAbove il = i → (w l).succAbove jl = j →
        @dist (Fin 5) (mF k).toDist ik jk = @dist (Fin 5) (mF l).toDist il jl := by
    intro k l i j hik hil hjk hjl ik jk il jl eik ejk eil ejl
    by_cases hij : i = j
    · subst hij
      have hik' : ik = jk := Fin.succAbove_right_injective (eik.trans ejk.symm)
      have hil' : il = jl := Fin.succAbove_right_injective (eil.trans ejl.symm)
      subst hik' hil'
      rw [@dist_self (Fin 5) (mF k).toPseudoMetricSpace,
        @dist_self (Fin 5) (mF l).toPseudoMetricSpace]
    by_cases hkl : k = l
    · subst hkl
      have hik' : ik = il := Fin.succAbove_right_injective (eik.trans eil.symm)
      have hjk' : jk = jl := Fin.succAbove_right_injective (ejk.trans ejl.symm)
      subst hik' hjk'; rfl
    let S4 : Finset (Fin 6) := Finset.univ \ {w k, w l}
    have hcard4 : S4.card = 4 := by
      have hcard2 : ({w k, w l} : Finset (Fin 6)).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        simp [hw.ne hkl]
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {w k, w l}
      rw [Finset.univ_inter, Finset.card_fin, hcard2] at hs
      change S4.card + 2 = 6 at hs; omega
    let e4 : Fin 4 ≃ S4 := (Fintype.equivFinOfCardEq (by simp [hcard4])).symm
    let z : Fin 4 → Fin 6 := fun t ↦ (e4 t).1
    have hz : Function.Injective z := Subtype.val_injective.comp e4.injective
    have hz_not_k : ∀ t : Fin 4, z t ≠ w k := fun t ↦ by
      have hm := (Finset.mem_sdiff.mp (e4 t).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hm.1
    have hz_not_l : ∀ t : Fin 4, z t ≠ w l := fun t ↦ by
      have hm := (Finset.mem_sdiff.mp (e4 t).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hm.2
    obtain ⟨fk, hfk, efk⟩ := fin4_to_fin5_of_mem hz hz_not_k
    obtain ⟨fl, hfl, efl⟩ := fin4_to_fin5_of_mem hz hz_not_l
    let mk4 : MetricSpace (Fin 4) := MetricSpace.induced fk hfk (mF k)
    let ml4 : MetricSpace (Fin 4) := MetricSpace.induced fl hfl (mF l)
    have hmk4 : (T.pullback z hz).IsEuclideanCompatibleMetric mk4 :=
      isEuclideanCompatibleMetric_pullback_eq hfk Fin.succAbove_right_injective hz efk (hmF k)
    have hml4 : (T.pullback z hz).IsEuclideanCompatibleMetric ml4 :=
      isEuclideanCompatibleMetric_pullback_eq hfl Fin.succAbove_right_injective hz efl (hmF l)
    obtain ⟨a, b, c, hak, hal, hbk, hbl, hck, hcl, hab, hbc, hac, hnd_abc⟩ := hoverlap k l hkl
    have z_surj : ∀ u : Fin 6, u ≠ w k → u ≠ w l → ∃ t : Fin 4, z t = u := fun u huk hul ↦ by
      have huS : u ∈ S4 := by
        simp only [S4, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or]
        exact ⟨huk, hul⟩
      exact ⟨e4.symm ⟨u, huS⟩, congrArg Subtype.val (e4.apply_symm_apply ⟨u, huS⟩)⟩
    obtain ⟨ta, hta⟩ := z_surj a hak hal
    obtain ⟨tb, htb⟩ := z_surj b hbk hbl
    obtain ⟨tc, htc⟩ := z_surj c hck hcl
    have hnot4 : ∃ u v r : Fin 4, u ≠ v ∧ v ≠ r ∧ u ≠ r ∧ ¬ T.Collinear (z u) (z v) (z r) :=
      ⟨ta, tb, tc, fun h ↦ hab (hta.symm.trans ((congrArg z h).trans htb)),
        fun h ↦ hbc (htb.symm.trans ((congrArg z h).trans htc)),
        fun h ↦ hac (hta.symm.trans ((congrArg z h).trans htc)), by rwa [hta, htb, htc]⟩
    obtain ⟨_, huniq⟩ := exists_unique_metric_fin4_of_not_all_collinear heuc hsac hmet hz hnot4
    obtain ⟨c, _, hc_eq⟩ := huniq mk4 ml4 hmk4 hml4
    obtain ⟨tp, htp⟩ := z_surj p (hp_not k) (hp_not l)
    obtain ⟨tq, htq⟩ := z_surj q (hq_not k) (hq_not l)
    have hfk_p : fk tp = Classical.choose (fin6_exists_succAbove_eq (hp_not k)) :=
      Fin.succAbove_right_injective ((congrFun efk tp).trans
        (htp.trans (Classical.choose_spec (fin6_exists_succAbove_eq (hp_not k))).symm))
    have hfk_q : fk tq = Classical.choose (fin6_exists_succAbove_eq (hq_not k)) :=
      Fin.succAbove_right_injective ((congrFun efk tq).trans
        (htq.trans (Classical.choose_spec (fin6_exists_succAbove_eq (hq_not k))).symm))
    have hfl_p : fl tp = Classical.choose (fin6_exists_succAbove_eq (hp_not l)) :=
      Fin.succAbove_right_injective ((congrFun efl tp).trans
        (htp.trans (Classical.choose_spec (fin6_exists_succAbove_eq (hp_not l))).symm))
    have hfl_q : fl tq = Classical.choose (fin6_exists_succAbove_eq (hq_not l)) :=
      Fin.succAbove_right_injective ((congrFun efl tq).trans
        (htq.trans (Classical.choose_spec (fin6_exists_succAbove_eq (hq_not l))).symm))
    have hc1 : c = 1 := by
      have hpq_e := hc_eq tp tq
      change @dist (Fin 5) (mF l).toDist (fl tp) (fl tq) =
        c * @dist (Fin 5) (mF k).toDist (fk tp) (fk tq) at hpq_e
      rw [hfk_p, hfk_q, hfl_p, hfl_q, hmF_pq k, hmF_pq l, mul_one] at hpq_e
      exact hpq_e.symm
    obtain ⟨ti, hti⟩ := z_surj i hik hil
    obtain ⟨tj, htj⟩ := z_surj j hjk hjl
    have hij_e := hc_eq ti tj
    rw [hc1, one_mul] at hij_e
    have hfk_i : fk ti = ik :=
      Fin.succAbove_right_injective ((congrFun efk ti).trans (hti.trans eik.symm))
    have hfk_j : fk tj = jk :=
      Fin.succAbove_right_injective ((congrFun efk tj).trans (htj.trans ejk.symm))
    have hfl_i : fl ti = il :=
      Fin.succAbove_right_injective ((congrFun efl ti).trans (hti.trans eil.symm))
    have hfl_j : fl tj = jl :=
      Fin.succAbove_right_injective ((congrFun efl tj).trans (htj.trans ejl.symm))
    change @dist (Fin 5) (mF l).toDist (fl ti) (fl tj) =
      @dist (Fin 5) (mF k).toDist (fk ti) (fk tj) at hij_e
    rw [hfk_i, hfk_j, hfl_i, hfl_j] at hij_e
    exact hij_e.symm
  have ex_triple_facet : ∀ i j r : Fin 6, ∃ k : Fin 4, i ≠ w k ∧ j ≠ w k ∧ r ≠ w k := by
    intro i j r
    let W : Finset (Fin 6) := Finset.image w Finset.univ
    have hW4 : W.card = 4 := by rw [Finset.card_image_of_injective _ hw, Finset.card_fin]
    have hsub3 : ({i, j, r} : Finset (Fin 6)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hne : (W \ {i, j, r}).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_sdiff := Finset.card_sdiff_add_card_inter W ({i, j, r} : Finset (Fin 6))
      have hinter_le : (W ∩ ({i, j, r} : Finset (Fin 6))).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hsub3
      omega
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_image] at hv
    obtain ⟨⟨k, _, rfl⟩, hnotin⟩ := hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin
    exact ⟨k, Ne.symm hnotin.1, Ne.symm hnotin.2.1, Ne.symm hnotin.2.2⟩
  let d : Fin 6 → Fin 6 → ℝ := fun i j ↦
    let k := Classical.choose (ex_triple_facet i j j)
    let h := Classical.choose_spec (ex_triple_facet i j j)
    @dist (Fin 5) (mF k).toDist (Classical.choose (fin6_exists_succAbove_eq h.1))
      (Classical.choose (fin6_exists_succAbove_eq h.2.1))
  have d_eq_facet : ∀ {i j : Fin 6} {k : Fin 4} (hik : i ≠ w k) (hjk : j ≠ w k)
      {ik jk : Fin 5} (eik : (w k).succAbove ik = i) (ejk : (w k).succAbove jk = j),
      d i j = @dist (Fin 5) (mF k).toDist ik jk := by
    intro i j k hik hjk ik jk eik ejk
    dsimp only [d]
    let k₀ := Classical.choose (ex_triple_facet i j j)
    have h₀ := Classical.choose_spec (ex_triple_facet i j j)
    exact overlap_agree k₀ k i j h₀.1 hik h₀.2.1 hjk _ _ ik jk
      (Classical.choose_spec (fin6_exists_succAbove_eq h₀.1))
      (Classical.choose_spec (fin6_exists_succAbove_eq h₀.2.1)) eik ejk
  have hd_self : ∀ i : Fin 6, d i i = 0 := fun i ↦ by
    obtain ⟨k, hik, _, _⟩ := ex_triple_facet i i i
    obtain ⟨ik, eik⟩ := fin6_exists_succAbove_eq hik
    rw [d_eq_facet hik hik eik eik, @dist_self (Fin 5) (mF k).toPseudoMetricSpace]
  have hd_comm : ∀ i j : Fin 6, d i j = d j i := fun i j ↦ by
    obtain ⟨k, hik, hjk, _⟩ := ex_triple_facet i j j
    obtain ⟨ik, eik⟩ := fin6_exists_succAbove_eq hik
    obtain ⟨jk, ejk⟩ := fin6_exists_succAbove_eq hjk
    rw [d_eq_facet hik hjk eik ejk, d_eq_facet hjk hik ejk eik,
      @dist_comm (Fin 5) (mF k).toPseudoMetricSpace]
  have hd_pos : ∀ i j : Fin 6, i ≠ j → 0 < d i j := fun i j hij ↦ by
    obtain ⟨k, hik, hjk, _⟩ := ex_triple_facet i j j
    obtain ⟨ik, eik⟩ := fin6_exists_succAbove_eq hik
    obtain ⟨jk, ejk⟩ := fin6_exists_succAbove_eq hjk
    have hne : ik ≠ jk := fun h ↦ hij (eik.symm.trans ((congrArg (w k).succAbove h).trans ejk))
    rw [d_eq_facet hik hjk eik ejk]
    exact (@dist_pos (Fin 5) (mF k)).mpr hne
  have hd_triple : ∀ {i j r : Fin 6}, i ≠ j → j ≠ r → i ≠ r →
      ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, r]),
        (T.pullback ![i, j, r] hinj').IsEuclideanCompatibleMetric m3 ∧
        d i j = @dist (Fin 3) m3.toDist 0 1 ∧
        d j r = @dist (Fin 3) m3.toDist 1 2 ∧
        d i r = @dist (Fin 3) m3.toDist 0 2 := by
    intro i j r hij hjr hir
    obtain ⟨k, hik, hjk, hrk⟩ := ex_triple_facet i j r
    obtain ⟨ik, eik⟩ := fin6_exists_succAbove_eq hik
    obtain ⟨jk, ejk⟩ := fin6_exists_succAbove_eq hjk
    obtain ⟨rk, erk⟩ := fin6_exists_succAbove_eq hrk
    refine metric_pullback_from_fin (hmF k) d (fun p q ↦ ?_) hij hjr hir ik jk rk eik ejk erk
    exact d_eq_facet (Fin.succAbove_ne (w k) p) (Fin.succAbove_ne (w k) q) rfl rfl
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

private lemma fin4_vec_injective {α : Type*} {a b c d : α}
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

private lemma fin6_of_four_collinear {T : Metric.AngleSpace (Fin 6)}
    (heucT : T.IsEuclidean) (hsacT : SatisfiesSecondAxiomOfCollinearity T)
    (hmetT : SatisfiesTetragonMetrizability T)
    (hnotT : ∃ i j k : Fin 6, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ T.Collinear i j k)
    {a b c d : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcol1 : T.Collinear a b c) (hcol2 : T.Collinear a b d) :
    ∃ m : MetricSpace (Fin 6), T.IsEuclideanCompatibleMetric m := by
  have hcomp2 : (Finset.univ \ ({a, b, c, d} : Finset (Fin 6))).card = 2 := by
    have hcard4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, had, hbc, hbd, hcd]
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {a, b, c, d}
    rw [Finset.univ_inter, Finset.card_fin, hcard4] at hs
    omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by rw [hcomp2]; decide)
  rw [Finset.mem_sdiff] at he hf
  have he_not : e ∉ ({a, b, c, d} : Finset (Fin 6)) := he.2
  have hf_not : f ∉ ({a, b, c, d} : Finset (Fin 6)) := hf.2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not hf_not
  have hcol4 : ∀ u v r : Fin 6, u ∈ ({a, b, c, d} : Set (Fin 6)) →
      v ∈ ({a, b, c, d} : Set (Fin 6)) → r ∈ ({a, b, c, d} : Set (Fin 6)) →
      u ≠ v → v ≠ r → u ≠ r → T.Collinear u v r :=
    strong_trans_four hab hcol1 hcol2
  have hex_off : ∃ z ∈ ({e, f} : Set (Fin 6)), ∀ u v : Fin 6,
      u ∈ ({a, b, c, d} : Set (Fin 6)) → v ∈ ({a, b, c, d} : Set (Fin 6)) →
      u ≠ v → ¬ T.Collinear u v z := by
    by_contra hboth
    push Not at hboth
    obtain ⟨u₁, v₁, hu₁, hv₁, hu₁v₁, hc_e⟩ := hboth e (Or.inl rfl)
    obtain ⟨u₂, v₂, hu₂, hv₂, hu₂v₂, hc_f⟩ := hboth f (Or.inr rfl)
    have hcol5 := collinear_insert_of_collinear_pair hcol4 hu₁ hv₁ hu₁v₁ hc_e
    have hcol6 := collinear_insert_of_collinear_pair hcol5 (Or.inr hu₂) (Or.inr hv₂) hu₂v₂ hc_f
    have hall : ∀ t : Fin 6, t ∈ insert f (insert e ({a, b, c, d} : Set (Fin 6))) := by
      intro t
      by_contra hnt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnt
      have hnt_fin : t ∉ ({f, e, a, b, c, d} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnt
      have hf_fin : f ∉ ({e, a, b, c, d} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hef.symm, hf_not.1, hf_not.2.1, hf_not.2.2.1, hf_not.2.2.2⟩
      have he_fin : e ∉ ({a, b, c, d} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact he_not
      have ha_fin : a ∉ ({b, c, d} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac, had⟩
      have hb_fin : b ∉ ({c, d} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hbd⟩
      have hc_fin : c ∉ ({d} : Finset (Fin 6)) := by
        simp only [Finset.mem_singleton]; exact hcd
      have hcard7 : ({t, f, e, a, b, c, d} : Finset (Fin 6)).card = 7 := by
        rw [Finset.card_insert_of_notMem hnt_fin, Finset.card_insert_of_notMem hf_fin,
          Finset.card_insert_of_notMem he_fin, Finset.card_insert_of_notMem ha_fin,
          Finset.card_insert_of_notMem hb_fin, Finset.card_insert_of_notMem hc_fin,
          Finset.card_singleton]
      have hle := Finset.card_le_univ ({t, f, e, a, b, c, d} : Finset (Fin 6))
      rw [Fintype.card_fin] at hle; omega
    obtain ⟨i, j, k, hij, hjk, hik, hnd_ijk⟩ := hnotT
    exact hnd_ijk (hcol6 i j k (hall i) (hall j) (hall k) hij hjk hik)
  obtain ⟨e', he'_mem, he'_off⟩ := hex_off
  let f' : Fin 6 := if e' = e then f else e
  have he'f' : e' ≠ f' := by
    rcases he'_mem with rfl | rfl
    · simp [f', hef]
    · simp [f', hef.symm]
  have he'_not : e' ≠ a ∧ e' ≠ b ∧ e' ≠ c ∧ e' ≠ d := by
    rcases he'_mem with rfl | rfl <;> assumption
  have hf'_not : f' ≠ a ∧ f' ≠ b ∧ f' ≠ c ∧ f' ≠ d := by
    rcases he'_mem with rfl | rfl
    · simp [f', hf_not]
    · simp [f', hef.symm, he_not]
  have he'a : a ≠ e' := he'_not.1.symm
  have he'b : b ≠ e' := he'_not.2.1.symm
  have he'c : c ≠ e' := he'_not.2.2.1.symm
  have he'd : d ≠ e' := he'_not.2.2.2.symm
  let w : Fin 4 → Fin 6 := ![a, b, c, d]
  have hw0 : w 0 = a := rfl
  have hw1 : w 1 = b := rfl
  have hw2 : w 2 = c := rfl
  have hw3 : w 3 = d := rfl
  have hw : Function.Injective w := fin4_vec_injective hab hac had hbc hbd hcd
  have hmem_a : a ∈ ({a, b, c, d} : Set (Fin 6)) := Or.inl rfl
  have hmem_b : b ∈ ({a, b, c, d} : Set (Fin 6)) := Or.inr (Or.inl rfl)
  have hmem_c : c ∈ ({a, b, c, d} : Set (Fin 6)) := Or.inr (Or.inr (Or.inl rfl))
  have hmem_d : d ∈ ({a, b, c, d} : Set (Fin 6)) := Or.inr (Or.inr (Or.inr rfl))
  have hne_ew : ∀ k : Fin 4, e' ≠ w k := fun k ↦ by
    fin_cases k
    · exact hw0 ▸ he'_not.1
    · exact hw1 ▸ he'_not.2.1
    · exact hw2 ▸ he'_not.2.2.1
    · exact hw3 ▸ he'_not.2.2.2
  have hne_fw : ∀ k : Fin 4, f' ≠ w k := fun k ↦ by
    fin_cases k
    · exact hw0 ▸ hf'_not.1
    · exact hw1 ▸ hf'_not.2.1
    · exact hw2 ▸ hf'_not.2.2.1
    · exact hw3 ▸ hf'_not.2.2.2
  refine glue_fin6_four_facets heucT hsacT hmetT w hw e' f' he'f' hne_ew hne_fw ?_ ?_
  · intro k
    exact exists_metric_fin5 heucT hsacT hmetT Fin.succAbove_right_injective
  · intro k l hkl
    have ex_pair : ∃ u v : Fin 6, u ≠ v ∧ u ∈ ({a, b, c, d} : Set (Fin 6)) ∧
        v ∈ ({a, b, c, d} : Set (Fin 6)) ∧ u ≠ w k ∧ u ≠ w l ∧ v ≠ w k ∧ v ≠ w l := by
      fin_cases k <;> fin_cases l
      · exact absurd rfl hkl
      · exact ⟨c, d, hcd, hmem_c, hmem_d, hw0 ▸ hac.symm, hw1 ▸ hbc.symm,
          hw0 ▸ had.symm, hw1 ▸ hbd.symm⟩
      · exact ⟨b, d, hbd, hmem_b, hmem_d, hw0 ▸ hab.symm, hw2 ▸ hbc,
          hw0 ▸ had.symm, hw2 ▸ hcd.symm⟩
      · exact ⟨b, c, hbc, hmem_b, hmem_c, hw0 ▸ hab.symm, hw3 ▸ hbd,
          hw0 ▸ hac.symm, hw3 ▸ hcd⟩
      · exact ⟨c, d, hcd, hmem_c, hmem_d, hw1 ▸ hbc.symm, hw0 ▸ hac.symm,
          hw1 ▸ hbd.symm, hw0 ▸ had.symm⟩
      · exact absurd rfl hkl
      · exact ⟨a, d, had, hmem_a, hmem_d, hw1 ▸ hab, hw2 ▸ hac,
          hw1 ▸ hbd.symm, hw2 ▸ hcd.symm⟩
      · exact ⟨a, c, hac, hmem_a, hmem_c, hw1 ▸ hab, hw3 ▸ had,
          hw1 ▸ hbc.symm, hw3 ▸ hcd⟩
      · exact ⟨b, d, hbd, hmem_b, hmem_d, hw2 ▸ hbc, hw0 ▸ hab.symm,
          hw2 ▸ hcd.symm, hw0 ▸ had.symm⟩
      · exact ⟨a, d, had, hmem_a, hmem_d, hw2 ▸ hac, hw1 ▸ hab,
          hw2 ▸ hcd.symm, hw1 ▸ hbd.symm⟩
      · exact absurd rfl hkl
      · exact ⟨a, b, hab, hmem_a, hmem_b, hw2 ▸ hac, hw3 ▸ had,
          hw2 ▸ hbc, hw3 ▸ hbd⟩
      · exact ⟨b, c, hbc, hmem_b, hmem_c, hw3 ▸ hbd, hw0 ▸ hab.symm,
          hw3 ▸ hcd, hw0 ▸ hac.symm⟩
      · exact ⟨a, c, hac, hmem_a, hmem_c, hw3 ▸ had, hw1 ▸ hab,
          hw3 ▸ hcd, hw1 ▸ hbc.symm⟩
      · exact ⟨a, b, hab, hmem_a, hmem_b, hw3 ▸ had, hw2 ▸ hac,
          hw3 ▸ hbd, hw2 ▸ hbc⟩
      · exact absurd rfl hkl
    obtain ⟨u, v, huv, hu, hv, huk, hul, hvk, hvl⟩ := ex_pair
    have hek : e' ≠ w k := hne_ew k
    have hel : e' ≠ w l := hne_ew l
    have hue : u ≠ e' := by
      rcases hu with rfl | rfl | rfl | rfl
      · exact he'a
      · exact he'b
      · exact he'c
      · exact he'd
    have hve : v ≠ e' := by
      rcases hv with rfl | rfl | rfl | rfl
      · exact he'a
      · exact he'b
      · exact he'c
      · exact he'd
    exact ⟨u, v, e', huk, hul, hvk, hvl, hek, hel, huv, hve, hue, he'_off u v hu hv huv⟩

private lemma fin6_of_no_four_collinear {T : Metric.AngleSpace (Fin 6)}
    (heucT : T.IsEuclidean) (hsacT : SatisfiesSecondAxiomOfCollinearity T)
    (hmetT : SatisfiesTetragonMetrizability T)
    (h4 : ¬ ∃ a b c d : Fin 6, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      T.Collinear a b c ∧ T.Collinear a b d) :
    ∃ m : MetricSpace (Fin 6), T.IsEuclideanCompatibleMetric m := by
  have hnot_any4 : ∀ i j r s : Fin 6, i ≠ j → i ≠ r → i ≠ s → j ≠ r → j ≠ s → r ≠ s →
      ∃ a b c : Fin 6, a ∈ ({i, j, r, s} : Set (Fin 6)) ∧ b ∈ ({i, j, r, s} : Set (Fin 6)) ∧
        c ∈ ({i, j, r, s} : Set (Fin 6)) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ T.Collinear a b c := by
    intro i j r s hij hir his hjr hjs hrs
    by_contra hcol
    push Not at hcol
    by_cases c1 : T.Collinear i j r
    · exact h4 ⟨i, j, r, s, hij, hir, his, hjr, hjs, hrs, c1,
        hcol i j s (by simp) (by simp) (by simp) hij hjs his⟩
    · exact c1 (hcol i j r (by simp) (by simp) (by simp) hij hjr hir)
  let w : Fin 4 → Fin 6 := ![2, 3, 4, 5]
  have hw : Function.Injective w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
  refine glue_fin6_four_facets heucT hsacT hmetT w hw 0 1 (by decide)
    (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide) ?_ ?_
  · intro k
    let y := (w k).succAbove
    have hy : Function.Injective y := Fin.succAbove_right_injective
    exact exists_metric_fin5 heucT hsacT hmetT hy
  · intro k l hkl
    let S4 : Finset (Fin 6) := Finset.univ \ {w k, w l}
    have hcard4 : S4.card = 4 := by
      have hcard2 : ({w k, w l} : Finset (Fin 6)).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hw.ne hkl]
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {w k, w l}
      rw [Finset.univ_inter, Finset.card_fin, hcard2] at hs
      change S4.card + 2 = 6 at hs; omega
    let e4 : Fin 4 ≃ S4 := (Fintype.equivFinOfCardEq (by simp [hcard4])).symm
    let z : Fin 4 → Fin 6 := fun t ↦ (e4 t).1
    have hz : Function.Injective z := Subtype.val_injective.comp e4.injective
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hnd⟩ := hnot_any4 (z 0) (z 1) (z 2) (z 3)
      (hz.ne (by decide)) (hz.ne (by decide)) (hz.ne (by decide))
      (hz.ne (by decide)) (hz.ne (by decide)) (hz.ne (by decide))
    have inS : ∀ t ∈ ({z 0, z 1, z 2, z 3} : Set (Fin 6)), t ≠ w k ∧ t ≠ w l := by
      intro t ht
      have htS : t ∈ S4 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact (e4 _).2
      have h := (Finset.mem_sdiff.mp htS).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h
    exact ⟨a, b, c, (inS a ha).1, (inS a ha).2, (inS b hb).1, (inS b hb).2,
      (inS c hc).1, (inS c hc).2, hab, hbc, hac, hnd⟩

/-- **Six-point metrizability (Claim 2, `manuscript.tex:531-547`)**: in any Euclidean angle
space `S` satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`,
every injective 6-point configuration `x : Fin 6 → X` admits a Euclidean-compatible metric on its
pullback. -/
theorem exists_metric_fin6 {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) {x : Fin 6 → X} (hinj : Function.Injective x) :
    ∃ m : MetricSpace (Fin 6), (S.pullback x hinj).IsEuclideanCompatibleMetric m := by
  let T : Metric.AngleSpace (Fin 6) := S.pullback x hinj
  have heucT : T.IsEuclidean := AngleSpace.isEuclidean_pullback heuc x hinj
  have hsacT : SatisfiesSecondAxiomOfCollinearity T :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac x hinj
  have hmetT : SatisfiesTetragonMetrizability T :=
    satisfiesTetragonMetrizability_pullback hmet x hinj
  by_cases hnotT : ∃ i j k : Fin 6, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ T.Collinear i j k
  · by_cases h4 : ∃ a b c d : Fin 6, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        T.Collinear a b c ∧ T.Collinear a b d
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcol1, hcol2⟩ := h4
      exact fin6_of_four_collinear heucT hsacT hmetT hnotT hab hac had hbc hbd hcd hcol1 hcol2
    · exact fin6_of_no_four_collinear heucT hsacT hmetT h4
  · push Not at hnotT
    refine exists_euclideanCompatible_metric_of_isTrivial_fintype
      (by rw [Fintype.card_fin]; decide) ?_
    rw [AngleSpace.isTrivial_def]
    exact hnotT

private lemma fin6_vec_injective_of_card_six {X : Type*} [DecidableEq X]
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

/-- **Global compatibility `(i)` from `(EC1)`–`(EC3)`**: every Euclidean angle space `S`
satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability` satisfies
`SatisfiesGlobalCompatibilityI S`. -/
theorem satisfiesGlobalCompatibilityI_of_ec {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) :
    SatisfiesGlobalCompatibilityI S := by
  classical
  rw [satisfiesGlobalCompatibilityI_iff]
  intro A B A' B' C D lam hAB hA'B' hnot1 hnot2 hnot3
  by_cases hCD : C = D
  · subst hCD; simp
  have finish_with : ∀ {n : ℕ} (z : Fin n → X) (hz : Function.Injective z)
      (m : MetricSpace (Fin n)), (S.pullback z hz).IsEuclideanCompatibleMetric m →
      A ∈ Set.range z → B ∈ Set.range z → A' ∈ Set.range z → B' ∈ Set.range z →
      C ∈ Set.range z → D ∈ Set.range z →
      propagatedDist S A' B' (propagatedDist S A B lam A' B') C D =
        propagatedDist S A B lam C D := by
    intro n z hz m hm ⟨iA, hiA⟩ ⟨iB, hiB⟩ ⟨iA', hiA'⟩ ⟨iB', hiB'⟩ ⟨iC, hiC⟩ ⟨iD, hiD⟩
    rw [← hiA, ← hiB, ← hiA', ← hiB', ← hiC, ← hiD,
      ← propagatedDist_pullback z hz, ← propagatedDist_pullback z hz,
      ← propagatedDist_pullback z hz,
      propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB)))
        (fun h ↦ hA'B' (hiA'.symm.trans ((congrArg z h).trans hiB')))
        ((notAllCollinear4_pullback_iff hz).mpr (by simpa [hiA, hiB, hiA', hiB'] using hnot2)),
      propagatedDist_eq_dist_ratio hm (fun h ↦ hA'B' (hiA'.symm.trans ((congrArg z h).trans hiB')))
        (fun h ↦ hCD (hiC.symm.trans ((congrArg z h).trans hiD)))
        ((notAllCollinear4_pullback_iff hz).mpr (by simpa [hiA', hiB', hiC, hiD] using hnot3)),
      propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (hiA.symm.trans ((congrArg z h).trans hiB)))
        (fun h ↦ hCD (hiC.symm.trans ((congrArg z h).trans hiD)))
        ((notAllCollinear4_pullback_iff hz).mpr (by simpa [hiA, hiB, hiC, hiD] using hnot1))]
    have hd_A'B' : @dist (Fin n) m.toDist iA' iB' ≠ 0 :=
      ((@dist_pos (Fin n) m).mpr (fun h ↦ hA'B' (hiA'.symm.trans ((congrArg z h).trans hiB')))).ne'
    field_simp
  let S0 : Finset X := {A, B, A', B', C, D}
  have hAS0 : A ∈ S0 := by simp [S0]
  have hBS0 : B ∈ S0 := by simp [S0]
  have hA'S0 : A' ∈ S0 := by simp [S0]
  have hB'S0 : B' ∈ S0 := by simp [S0]
  have hCS0 : C ∈ S0 := by simp [S0]
  have hDS0 : D ∈ S0 := by simp [S0]
  have lift : ∀ t ∈ ({A, B, C, D} : Set X), t ∈ S0 := fun t ht ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hAS0
    · exact hBS0
    · exact hCS0
    · exact hDS0
  obtain ⟨u, hu, v, hv, r, hr, huv, hvr, hur, hnd⟩ := notAllCollinear4_iff.mp hnot1
  have hcard_le6 : S0.card ≤ 6 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))))
  have hcard_ge3 : 3 ≤ S0.card := by
    have hsub3 : ({u, v, r} : Finset X) ⊆ S0 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with htu | htv | htr
      · rw [htu]; exact lift u hu
      · rw [htv]; exact lift v hv
      · rw [htr]; exact lift r hr
    have h3 : ({u, v, r} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [huv, hur, hvr]
    exact h3 ▸ Finset.card_le_card hsub3
  let k := S0.card
  let e : Fin k ≃ S0 := (Fintype.equivFinOfCardEq (Fintype.card_coe S0)).symm
  let y : Fin k → X := fun i ↦ (e i).1
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have ex_idx : ∀ t ∈ S0, ∃ i : Fin k, y i = t := fun t ht ↦
    ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩
  obtain ⟨iu, hiu⟩ := ex_idx u (lift u hu)
  obtain ⟨iv, hiv⟩ := ex_idx v (lift v hv)
  obtain ⟨ir, hir⟩ := ex_idx r (lift r hr)
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with hk3 | hk4 | hk5 | hk6
  · obtain ⟨m, hm⟩ := exists_euclideanCompatible_metric_trigon (by simp [hk3])
      (S.pullback y hy) (AngleSpace.isEuclidean_pullback heuc y hy)
    exact finish_with y hy m hm (ex_idx A hAS0) (ex_idx B hBS0) (ex_idx A' hA'S0)
      (ex_idx B' hB'S0) (ex_idx C hCS0) (ex_idx D hDS0)
  · let e4 : Fin 4 ≃ Fin k := (Fin.castOrderIso hk4).toEquiv.symm
    let y4 := y ∘ e4
    have hy4 : Function.Injective y4 := hy.comp e4.injective
    have hnot4 : ∃ p q s : Fin 4, p ≠ q ∧ q ≠ s ∧ p ≠ s ∧ ¬ S.Collinear (y4 p) (y4 q) (y4 s) :=
      ⟨e4.symm iu, e4.symm iv, e4.symm ir,
        fun h ↦ huv (hiu.symm.trans ((congrArg y (e4.symm.injective h)).trans hiv)),
        fun h ↦ hvr (hiv.symm.trans ((congrArg y (e4.symm.injective h)).trans hir)),
        fun h ↦ hur (hiu.symm.trans ((congrArg y (e4.symm.injective h)).trans hir)),
        by dsimp only [y4, Function.comp_apply]
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
             hiu, hiv, hir]
           exact hnd⟩
    obtain ⟨⟨m4, hm4⟩, _⟩ := exists_unique_metric_fin4_of_not_all_collinear heuc hsac hmet hy4 hnot4
    have mem_y4 : ∀ t ∈ S0, t ∈ Set.range y4 := fun t ht ↦ by
      obtain ⟨i, hi⟩ := ex_idx t ht
      exact ⟨e4.symm i, by dsimp only [y4, Function.comp_apply]; rw [Equiv.apply_symm_apply, hi]⟩
    exact finish_with y4 hy4 m4 hm4 (mem_y4 A hAS0) (mem_y4 B hBS0) (mem_y4 A' hA'S0)
      (mem_y4 B' hB'S0) (mem_y4 C hCS0) (mem_y4 D hDS0)
  · let e5 : Fin 5 ≃ Fin k := (Fin.castOrderIso hk5).toEquiv.symm
    let y5 := y ∘ e5
    have hy5 : Function.Injective y5 := hy.comp e5.injective
    obtain ⟨m5, hm5⟩ := exists_metric_fin5 heuc hsac hmet hy5
    have mem_y5 : ∀ t ∈ S0, t ∈ Set.range y5 := fun t ht ↦ by
      obtain ⟨i, hi⟩ := ex_idx t ht
      exact ⟨e5.symm i, by dsimp only [y5, Function.comp_apply]; rw [Equiv.apply_symm_apply, hi]⟩
    exact finish_with y5 hy5 m5 hm5 (mem_y5 A hAS0) (mem_y5 B hBS0) (mem_y5 A' hA'S0)
      (mem_y5 B' hB'S0) (mem_y5 C hCS0) (mem_y5 D hDS0)
  · let y6 : Fin 6 → X := ![A, B, A', B', C, D]
    have hy6 : Function.Injective y6 := fin6_vec_injective_of_card_six hk6
    obtain ⟨m6, hm6⟩ := exists_metric_fin6 heuc hsac hmet hy6
    exact finish_with y6 hy6 m6 hm6 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨4, rfl⟩ ⟨5, rfl⟩

/-- **Metrizability of any non-degenerate polygon**: for `n ≥ 3`, every non-degenerate `n`-gon
`x : Fin n → X` in a Euclidean angle space `S` satisfying `SatisfiesSecondAxiomOfCollinearity`
and `SatisfiesTetragonMetrizability` admits a Euclidean-compatible metric. -/
theorem exists_metric_of_nonDegeneratePolygon
    {n : ℕ} (hn : 3 ≤ n) {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {x : Fin n → X} (hx : S.IsNonDegeneratePolygon x) :
    ∃ m : MetricSpace (Fin n),
      (S.pullback x ((AngleSpace.isNonDegeneratePolygon_def S x).mp
        hx).1).IsEuclideanCompatibleMetric m := by
  obtain ⟨hinj, hnd⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hx
  let T : Metric.AngleSpace (Fin n) := S.pullback x hinj
  have heucT : T.IsEuclidean := AngleSpace.isEuclidean_pullback heuc x hinj
  have hsacT : SatisfiesSecondAxiomOfCollinearity T :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac x hinj
  have hmetT : SatisfiesTetragonMetrizability T :=
    satisfiesTetragonMetrizability_pullback hmet x hinj
  have hg1T : SatisfiesGlobalCompatibilityI T :=
    satisfiesGlobalCompatibilityI_of_ec heucT hsacT hmetT
  have hndT : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ T.Collinear i j k :=
    fun i j k hij hjk hik hc ↦
      hnd i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hinj).mp hc)
  let a₀ : Fin n := ⟨0, by omega⟩
  let b₀ : Fin n := ⟨1, by omega⟩
  have hab₀ : a₀ ≠ b₀ := by simp [a₀, b₀, Fin.ext_iff]
  have notAll_of_not_base : ∀ {u v p q : Fin n}, u ≠ v → p ≠ q →
      ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) → NotAllCollinear4 T u v p q := by
    intro u v p q huv hpq hnotpair
    by_cases hpu : p = u
    · have hqv : q ≠ v := fun h ↦ hnotpair (Or.inl ⟨hpu, h⟩)
      exact notAllCollinear4_of_not_collinear (by simp) (by simp) (by simp [hpu]) huv
        hqv.symm (hpu ▸ hpq) (hndT u v q huv hqv.symm (hpu ▸ hpq))
    · by_cases hpv : p = v
      · have hqu : q ≠ u := fun h ↦ hnotpair (Or.inr ⟨hpv, h⟩)
        exact notAllCollinear4_of_not_collinear (by simp) (by simp) (by simp [hpv]) huv
          (hpv ▸ hpq) (Ne.symm hqu) (hndT u v q huv (hpv ▸ hpq) (Ne.symm hqu))
      · exact notAllCollinear4_of_not_collinear (by simp) (by simp) (by simp) huv
          (Ne.symm hpv) (Ne.symm hpu) (hndT u v p huv (Ne.symm hpv) (Ne.symm hpu))
  let d : Fin n → Fin n → ℝ := fun i j ↦ propagatedDist T a₀ b₀ 1 i j
  have hd_self : ∀ i, d i i = 0 := fun i ↦ propagatedDist_self T a₀ b₀ 1 i
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := by
    intro i j hij
    by_cases hpair : (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change 0 < propagatedDist T a₀ b₀ 1 a₀ b₀
        rw [propagatedDist_base T hab₀ 1]; norm_num
      · change 0 < propagatedDist T a₀ b₀ 1 b₀ a₀
        rw [propagatedDist_base_symm T hab₀ 1]; norm_num
    · exact propagatedDist_pos heucT hsacT hmetT hab₀ hij
        (notAll_of_not_base hab₀ hij hpair) zero_lt_one
  have hd_comm : ∀ i j, d i j = d j i := by
    intro i j
    by_cases hij : i = j; · subst hij; rfl
    by_cases hpair : (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change propagatedDist T a₀ b₀ 1 a₀ b₀ = propagatedDist T a₀ b₀ 1 b₀ a₀
        rw [propagatedDist_base T hab₀ 1, propagatedDist_base_symm T hab₀ 1]
      · change propagatedDist T a₀ b₀ 1 b₀ a₀ = propagatedDist T a₀ b₀ 1 a₀ b₀
        rw [propagatedDist_base T hab₀ 1, propagatedDist_base_symm T hab₀ 1]
    · exact propagatedDist_symm heucT hsacT hmetT hab₀ hij
        (notAll_of_not_base hab₀ hij hpair) 1
  have prop_step : ∀ {i j p q : Fin n}, i ≠ j → p ≠ q →
      ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) →
      propagatedDist T i j (propagatedDist T a₀ b₀ 1 i j) p q =
        propagatedDist T a₀ b₀ 1 p q := by
    intro i j p q hij hpq hnp
    by_cases hij_base : (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)
    · rcases hij_base with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [propagatedDist_base T hab₀ 1]
      · rw [propagatedDist_base_symm T hab₀ 1]
        exact (propagatedDist_symm_base heucT hsacT hmetT hab₀ hpq
          (notAll_of_not_base hab₀ hpq (by tauto)) 1).symm
    by_cases hpq_base : (p = a₀ ∧ q = b₀) ∨ (p = b₀ ∧ q = a₀)
    · have hnot_base_ij : NotAllCollinear4 T a₀ b₀ i j :=
        notAll_of_not_base hab₀ hij hij_base
      rcases hpq_base with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [propagatedDist_base T hab₀ 1]
        exact propagatedDist_reciprocal heucT hsacT hmetT hab₀ hij hnot_base_ij 1
      · rw [propagatedDist_base_symm T hab₀ 1,
          propagatedDist_symm heucT hsacT hmetT hij hab₀.symm
            (notAll_of_not_base hij hab₀.symm (by tauto))]
        exact propagatedDist_reciprocal heucT hsacT hmetT hab₀ hij hnot_base_ij 1
    exact (satisfiesGlobalCompatibilityI_iff.mp hg1T) a₀ b₀ i j p q 1 hab₀ hij
      (notAll_of_not_base hab₀ hpq hpq_base)
      (notAll_of_not_base hab₀ hij hij_base) (notAll_of_not_base hij hpq hnp)
  have hd_triple : ∀ {i j k : Fin n}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m3 ∧
        d i j = @dist (Fin 3) m3.toDist 0 1 ∧
        d j k = @dist (Fin 3) m3.toDist 1 2 ∧
        d i k = @dist (Fin 3) m3.toDist 0 2 := by
    intro i j k hij hjk hik
    let z : Fin 3 → Fin n := ![i, j, k]
    have hz : Function.Injective z := by
      intro p q hpq; fin_cases p <;> fin_cases q <;>
        first | rfl | exact absurd hpq hij | exact absurd hpq hij.symm |
          exact absurd hpq hjk | exact absurd hpq hjk.symm |
          exact absurd hpq hik | exact absurd hpq hik.symm
    have htrig := exists_euclideanCompatible_metric_trigon (Fintype.card_fin 3)
      (T.pullback z hz) (AngleSpace.isEuclidean_pullback heucT z hz)
    obtain ⟨m3, hm3, hm01⟩ :=
      pullback_metric_match_edge hz htrig 0 1 (by decide) (hd_pos i j hij)
    have hnd_z : ¬ (T.pullback z hz).Collinear 0 1 2 := fun h ↦
      hndT i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hz).mp h)
    have hm12 : d j k = @dist (Fin 3) m3.toDist 1 2 := by
      have hnot_12 : NotAllCollinear4 (T.pullback z hz) 0 1 1 2 :=
        notAllCollinear4_of_not_collinear (by simp) (by simp) (by simp)
          (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
          (by decide : (0 : Fin 3) ≠ 2) hnd_z
      have hratio := propagatedDist_eq_dist_of_isEuclideanCompatible hm3
        (by decide : (0 : Fin 3) ≠ 1) (Or.inr hnot_12) (C := 1) (D := 2)
      rw [hratio, propagatedDist_pullback, hm01]
      dsimp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact (prop_step hij hjk (by intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hij h1.symm | exact hik h2.symm)).symm
    have hm02 : d i k = @dist (Fin 3) m3.toDist 0 2 := by
      have hnot_02 : NotAllCollinear4 (T.pullback z hz) 0 1 0 2 :=
        notAllCollinear4_of_not_collinear (by simp) (by simp) (by simp)
          (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
          (by decide : (0 : Fin 3) ≠ 2) hnd_z
      have hratio := propagatedDist_eq_dist_of_isEuclideanCompatible hm3
        (by decide : (0 : Fin 3) ≠ 1) (Or.inr hnot_02) (C := 0) (D := 2)
      rw [hratio, propagatedDist_pullback, hm01]
      dsimp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact (prop_step hij hik (by intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hjk h2.symm | exact hij h1)).symm
    exact ⟨m3, hz, hm3, hm01.symm, hm12, hm02⟩
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

/-- **Global Compatibility Equivalence**: in any Euclidean angle
space `S` satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`,
forms `(i)` and `(ii)` of the Global Compatibility Condition are equivalent. -/
theorem satisfiesGlobalCompatibilityI_iff_II {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) :
    SatisfiesGlobalCompatibilityI S ↔ SatisfiesGlobalCompatibilityII S :=
  ⟨fun _ ↦ satisfiesGlobalCompatibilityII_of_ec heuc hmet,
   fun _ ↦ satisfiesGlobalCompatibilityI_of_ec heuc hsac hmet⟩

end Fin6AndEquivalence

end Papers.arxiv_2011_12152

end
