module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AGSS Isolated Small Cavity Packing (`exists_small_isolated_cavities`)

Proves the existence of at least `n / 20` empty-cavity Red gaps or at least `n / 960`
non-empty-cavity Red gaps with pairwise-disjoint extended cavities `M(g) = K(g) ∪ {parent(h(g))}`
and `|K(g)| ≤ 480`, via greedy depth-ordered hitting set + top-down 3-coloring + Markov bound.

## Main definitions
* `ArcTri.extCavMem`: extended cavity membership `M(g)`.

## Main results
* `exists_small_isolated_cavities`: Fast Path A or isolated small packing `I_small`.
-/

namespace Papers.arxiv_2007_08123

public section


/-- Extended cavity `M(g) = K(g) ∪ {parent(h(g))}` of point `p` at gap `g` in `T`. -/
@[expose] def ArcTri.extCavMem (H : Array Point2D) (T : ArcTri) (p : Point2D) (g : ℕ)
    (u : ℕ × ℕ × ℕ) : Prop :=
  (T.HasTri u.1 u.2.1 u.2.2 ∧ inCavity H[u.1]! H[u.2.1]! H[u.2.2]! p) ∨
  (∃ ra rb rc, T.cavRoot H p g = some (ra, rb, rc) ∧ T.triParent ra rb rc = some u)

/-- Iterated `triParent` ascent of `k` steps in `T`. -/
private def iterParent (T : ArcTri) : ℕ → ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ)
  | 0, u => some u
  | k + 1, u => (iterParent T k u).bind (fun v ↦ T.triParent v.1 v.2.1 v.2.2)

private theorem triParent_depth_spec {k : ℕ} :
    ∀ {t : ArcTri} {l r a b c pa pb pc : ℕ}, t.Valid k l r → t.HasTri a b c →
      t.triParent a b c = some (pa, pb, pc) →
      t.HasTri pa pb pc ∧ t.triDepth pa pb pc + 1 = t.triDepth a b c := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ _ _ ht; exact ht.elim
  | tri l' m' r' L R ihL ihR =>
    intro l r a b c pa pb pc hv ht hp
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
    · simp [ArcTri.triParent_tri] at hp
    · have hbL := ArcTri.hasTri_bounds hvL htL
      have hnr : ¬(a = l' ∧ b = m' ∧ c = r') := by omega
      have hcm : c ≤ m' := hbL.2.2.2.1
      cases L with
      | edge _ _ => exact htL.elim
      | tri lL mL rL LL LR =>
        have hvL' := hvL; rcases hvL' with ⟨hlL, hrL, _, _, _, _, _⟩; subst lL; subst rL
        rw [ArcTri.triParent_tri] at hp
        simp only [hnr, hcm, ↓reduceIte] at hp
        by_cases h1 : a = l' ∧ b = mL ∧ c = m'
        · rcases h1 with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩
          refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
          have hd1 : (ArcTri.tri a c r' (ArcTri.tri a b c LL LR) R).triDepth a c r' = 0 := by
            rw [ArcTri.triDepth_tri]; simp
          have hd2 : (ArcTri.tri a c r' (ArcTri.tri a b c LL LR) R).triDepth a b c =
              1 + (ArcTri.tri a b c LL LR).triDepth a b c := by
            rw [ArcTri.triDepth_tri]; split_ifs; omega
          have hd3 : (ArcTri.tri a b c LL LR).triDepth a b c = 0 := by
            rw [ArcTri.triDepth_tri]; simp
          omega
        · simp only [h1, ↓reduceIte] at hp
          obtain ⟨htP, hdP⟩ := ihL hvL htL hp
          have hbP := ArcTri.hasTri_bounds hvL htP
          have hnrP : ¬(pa = l' ∧ pb = m' ∧ pc = r') := by omega
          have hd1 : (ArcTri.tri l' m' r' (ArcTri.tri l' mL m' LL LR) R).triDepth pa pb pc =
              1 + (ArcTri.tri l' mL m' LL LR).triDepth pa pb pc := by
            rw [ArcTri.triDepth_tri]; simp [hnrP, hbP.2.2.2.1]
          have hd2 : (ArcTri.tri l' m' r' (ArcTri.tri l' mL m' LL LR) R).triDepth a b c =
              1 + (ArcTri.tri l' mL m' LL LR).triDepth a b c := by
            rw [ArcTri.triDepth_tri]; simp [hnr, hcm]
          refine ⟨Or.inr (Or.inl htP), by omega⟩
    · have hbR := ArcTri.hasTri_bounds hvR htR
      have hnr : ¬(a = l' ∧ b = m' ∧ c = r') := by omega
      have hcm : ¬ c ≤ m' := by omega
      cases R with
      | edge _ _ => exact htR.elim
      | tri lR mR rR RL RR =>
        have hvR' := hvR; rcases hvR' with ⟨hlR, hrR, _, _, _, _, _⟩; subst lR; subst rR
        rw [ArcTri.triParent_tri] at hp
        simp only [hnr, hcm, ↓reduceIte] at hp
        by_cases h1 : a = m' ∧ b = mR ∧ c = r'
        · rcases h1 with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩
          refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
          have hd1 : (ArcTri.tri l' a c L (ArcTri.tri a b c RL RR)).triDepth l' a c = 0 := by
            rw [ArcTri.triDepth_tri]; simp
          have hd2 : (ArcTri.tri l' a c L (ArcTri.tri a b c RL RR)).triDepth a b c =
              1 + (ArcTri.tri a b c RL RR).triDepth a b c := by
            rw [ArcTri.triDepth_tri]; split_ifs; omega
          have hd3 : (ArcTri.tri a b c RL RR).triDepth a b c = 0 := by
            rw [ArcTri.triDepth_tri]; simp
          omega
        · simp only [h1, ↓reduceIte] at hp
          obtain ⟨htP, hdP⟩ := ihR hvR htR hp
          have hbP := ArcTri.hasTri_bounds hvR htP
          have hnrP : ¬(pa = l' ∧ pb = m' ∧ pc = r') := by omega
          have hcmP : ¬ pc ≤ m' := by omega
          have hd1 : (ArcTri.tri l' m' r' L (ArcTri.tri m' mR r' RL RR)).triDepth pa pb pc =
              1 + (ArcTri.tri m' mR r' RL RR).triDepth pa pb pc := by
            rw [ArcTri.triDepth_tri]; simp [hnrP, hcmP]
          have hd2 : (ArcTri.tri l' m' r' L (ArcTri.tri m' mR r' RL RR)).triDepth a b c =
              1 + (ArcTri.tri m' mR r' RL RR).triDepth a b c := by
            rw [ArcTri.triDepth_tri]; simp [hnr, hcm]
          refine ⟨Or.inr (Or.inr htP), by omega⟩

/-- Each triangle in a binary `ArcTri` has at most two children. -/
private theorem triParent_at_most_two_children {k : ℕ} :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid k l r →
      ∀ (p u₁ u₂ u₃ : ℕ × ℕ × ℕ),
        t.HasTri u₁.1 u₁.2.1 u₁.2.2 → t.triParent u₁.1 u₁.2.1 u₁.2.2 = some p →
        t.HasTri u₂.1 u₂.2.1 u₂.2.2 → t.triParent u₂.1 u₂.2.1 u₂.2.2 = some p →
        t.HasTri u₃.1 u₃.2.1 u₃.2.2 → t.triParent u₃.1 u₃.2.1 u₃.2.2 = some p →
        u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ ht1; exact ht1.elim
  | tri l' m' r' L R ihL ihR =>
    intro l r hv p u₁ u₂ u₃ ht1 hp1 ht2 hp2 ht3 hp3
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    have hchild : ∀ u : ℕ × ℕ × ℕ, (ArcTri.tri l' m' r' L R).HasTri u.1 u.2.1 u.2.2 →
        (ArcTri.tri l' m' r' L R).triParent u.1 u.2.1 u.2.2 = some p →
        (p = (l', m', r') ∧
          ((match L with | .edge _ _ => False | .tri a b c _ _ => u = (a, b, c)) ∨
           (match R with | .edge _ _ => False | .tri a b c _ _ => u = (a, b, c)))) ∨
        (L.HasTri u.1 u.2.1 u.2.2 ∧ L.HasTri p.1 p.2.1 p.2.2 ∧
          L.triParent u.1 u.2.1 u.2.2 = some p) ∨
        (R.HasTri u.1 u.2.1 u.2.2 ∧ R.HasTri p.1 p.2.1 p.2.2 ∧
          R.triParent u.1 u.2.1 u.2.2 = some p) := by
      intro u ht hp
      rcases ht with ⟨h1, h2, h3⟩ | htL | htR
      · simp [ArcTri.triParent_tri, h1, h2, h3] at hp
      · have hbL := ArcTri.hasTri_bounds hvL htL
        have hnr : ¬(u.1 = l' ∧ u.2.1 = m' ∧ u.2.2 = r') := by omega
        have hcm : u.2.2 ≤ m' := hbL.2.2.2.1
        cases L with
        | edge _ _ => exact htL.elim
        | tri lL mL rL LL LR =>
          rw [ArcTri.triParent_tri] at hp
          simp only [hnr, hcm, ↓reduceIte] at hp
          by_cases h1 : u.1 = lL ∧ u.2.1 = mL ∧ u.2.2 = rL
          · rcases h1 with ⟨h1a, h1b, h1c⟩
            simp only [h1a, h1b, h1c, and_self, ↓reduceIte, Option.some.injEq] at hp
            exact Or.inl ⟨hp.symm, Or.inl (Prod.ext h1a (Prod.ext h1b h1c))⟩
          · simp only [h1, ↓reduceIte] at hp
            have ⟨hpL, _⟩ := triParent_depth_spec hvL htL hp
            exact Or.inr (Or.inl ⟨htL, hpL, hp⟩)
      · have hbR := ArcTri.hasTri_bounds hvR htR
        have hnr : ¬(u.1 = l' ∧ u.2.1 = m' ∧ u.2.2 = r') := by omega
        have hcm : ¬ u.2.2 ≤ m' := by omega
        cases R with
        | edge _ _ => exact htR.elim
        | tri lR mR rR RL RR =>
          rw [ArcTri.triParent_tri] at hp
          simp only [hnr, hcm, ↓reduceIte] at hp
          by_cases h1 : u.1 = lR ∧ u.2.1 = mR ∧ u.2.2 = rR
          · rcases h1 with ⟨h1a, h1b, h1c⟩
            simp only [h1a, h1b, h1c, and_self, ↓reduceIte, Option.some.injEq] at hp
            exact Or.inl ⟨hp.symm, Or.inr (Prod.ext h1a (Prod.ext h1b h1c))⟩
          · simp only [h1, ↓reduceIte] at hp
            have ⟨hpR, _⟩ := triParent_depth_spec hvR htR hp
            exact Or.inr (Or.inr ⟨htR, hpR, hp⟩)
    have hdisj_pL : ∀ h : L.HasTri p.1 p.2.1 p.2.2, p ≠ (l', m', r') ∧
      ¬ R.HasTri p.1 p.2.1 p.2.2 := by
      intro hL; have b1 := ArcTri.hasTri_bounds hvL hL
      refine ⟨fun heq ↦ by
        have h2 := b1.2.2.2.1; rw [heq] at h2; dsimp only at h2; omega, fun hR ↦ by
        have b2 := ArcTri.hasTri_bounds hvR hR; omega⟩
    have hdisj_pR : ∀ h : R.HasTri p.1 p.2.1 p.2.2, p ≠ (l', m', r') := by
      intro hR heq
      have b2 := ArcTri.hasTri_bounds hvR hR
      have h1 := b2.1; rw [heq] at h1; dsimp only at h1; omega
    rcases hchild u₁ ht1 hp1 with ⟨hpeq, h1⟩ | ⟨hu1L, hpL, hpp1⟩ | ⟨hu1R, hpR, hpp1⟩
    · rcases hchild u₂ ht2 hp2 with ⟨_, h2⟩ | ⟨_, hpL, _⟩ | ⟨_, hpR, _⟩
      · rcases hchild u₃ ht3 hp3 with ⟨_, h3⟩ | ⟨_, hpL, _⟩ | ⟨_, hpR, _⟩
        · cases L <;> cases R <;> simp only [or_false, false_or] at h1 h2 h3 <;>
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
            rcases h3 with rfl | rfl <;> simp
        · exact ((hdisj_pL hpL).1 hpeq).elim
        · exact (hdisj_pR hpR hpeq).elim
      · exact ((hdisj_pL hpL).1 hpeq).elim
      · exact (hdisj_pR hpR hpeq).elim
    · rcases hchild u₂ ht2 hp2 with ⟨hpeq, _⟩ | ⟨hu2L, _, hpp2⟩ | ⟨_, hpR, _⟩
      · exact ((hdisj_pL hpL).1 hpeq).elim
      · rcases hchild u₃ ht3 hp3 with ⟨hpeq, _⟩ | ⟨hu3L, _, hpp3⟩ | ⟨_, hpR, _⟩
        · exact ((hdisj_pL hpL).1 hpeq).elim
        · exact ihL hvL p u₁ u₂ u₃ hu1L hpp1 hu2L hpp2 hu3L hpp3
        · exact ((hdisj_pL hpL).2 hpR).elim
      · exact ((hdisj_pL hpL).2 hpR).elim
    · rcases hchild u₂ ht2 hp2 with ⟨hpeq, _⟩ | ⟨_, hpL, _⟩ | ⟨hu2R, _, hpp2⟩
      · exact (hdisj_pR hpR hpeq).elim
      · exact ((hdisj_pL hpL).2 hpR).elim
      · rcases hchild u₃ ht3 hp3 with ⟨hpeq, _⟩ | ⟨_, hpL, _⟩ | ⟨hu3R, _, hpp3⟩
        · exact (hdisj_pR hpR hpeq).elim
        · exact ((hdisj_pL hpL).2 hpR).elim
        · exact ihR hvR p u₁ u₂ u₃ hu1R hpp1 hu2R hpp2 hu3R hpp3

private theorem iterParent_mem_cav {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList)
    {T : ArcTri} (hvt : T.Valid H.size 0 (H.size - 1)) (hlc : T.LocallyConvex H)
    {ra rb rc : ℕ} (hroot : T.cavRoot H p j = some (ra, rb, rc))
    {u : ℕ × ℕ × ℕ} (htu : T.HasTri u.1 u.2.1 u.2.2)
    (hcav : inCavity H[u.1]! H[u.2.1]! H[u.2.2]! p) :
    ∀ k : ℕ, k ≤ T.triDepth u.1 u.2.1 u.2.2 - T.triDepth ra rb rc →
      ∃ v : ℕ × ℕ × ℕ, iterParent T k u = some v ∧
        T.HasTri v.1 v.2.1 v.2.2 ∧ inCavity H[v.1]! H[v.2.1]! H[v.2.2]! p ∧
        T.triDepth v.1 v.2.1 v.2.2 + k = T.triDepth u.1 u.2.1 u.2.2 ∧
        (k = T.triDepth u.1 u.2.1 u.2.2 - T.triDepth ra rb rc → v = (ra, rb, rc)) := by
  have hspec := (ArcTri.cavRoot_spec hj hH' T 0 (H.size - 1) hvt hlc (Nat.zero_le _) (by omega)).2
    ra rb rc hroot
  have hdu_ge : T.triDepth ra rb rc ≤ T.triDepth u.1 u.2.1 u.2.2 :=
    (hspec.2.2.1 u.1 u.2.1 u.2.2 htu hcav).2.2.2
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨u, rfl, htu, hcav, by omega, ?_⟩
    intro heq
    have hdeq : T.triDepth u.1 u.2.1 u.2.2 = T.triDepth ra rb rc := by omega
    rcases hspec.2.2.2 u.1 u.2.1 u.2.2 htu hcav with ⟨h1, h2, h3⟩ | ⟨pa, pb, pc, hp, htP, hcP⟩
    · exact Prod.ext h1 (Prod.ext h2 h3)
    · have hd1 := (triParent_depth_spec hvt htu hp).2
      have hd2 := (hspec.2.2.1 pa pb pc htP hcP).2.2.2
      omega
  | succ k ih =>
    intro hk
    obtain ⟨v, hit, htv, hcv, hdv, _⟩ := ih (by omega)
    have hv_ne : ¬(v.1 = ra ∧ v.2.1 = rb ∧ v.2.2 = rc) := by
      rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hdv; omega
    rcases hspec.2.2.2 v.1 v.2.1 v.2.2 htv hcv with heq | ⟨pa, pb, pc, hp, htP, hcP⟩
    · exact (hv_ne heq).elim
    · have hdp := (triParent_depth_spec hvt htv hp).2
      have hdp_ge := (hspec.2.2.1 pa pb pc htP hcP).2.2.2
      refine ⟨(pa, pb, pc), by simp [iterParent, hit, hp], htP, hcP, by dsimp only; omega, ?_⟩
      intro heq
      have hdeq : T.triDepth pa pb pc = T.triDepth ra rb rc := by omega
      rcases hspec.2.2.2 pa pb pc htP hcP with ⟨h1, h2, h3⟩ | ⟨qa, qb, qc, hqp, htQ, hcQ⟩
      · exact Prod.ext h1 (Prod.ext h2 h3)
      · have hd1 := (triParent_depth_spec hvt htP hqp).2
        have hd2 := (hspec.2.2.1 qa qb qc htQ hcQ).2.2.2
        omega

/-- If two cavities `K(g₁)` and `K(g₂)` intersect and `depth(h(g₁)) ≥ depth(h(g₂))`, then
`h(g₁) ∈ K(g₂)`. -/
private theorem cavRoot_mem_other_of_intersect {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {g₁ g₂ : ℕ} (hg1 : g₁ ∈ sp.redGaps) (hg2 : g₂ ∈ sp.redGaps)
    {r1 r2 u : ℕ × ℕ × ℕ}
    (hr1 : T_B.cavRoot sp.H_B (sp.gapPt H g₁) g₁ = some r1)
    (hr2 : T_B.cavRoot sp.H_B (sp.gapPt H g₂) g₂ = some r2)
    (hdep : T_B.triDepth r2.1 r2.2.1 r2.2.2 ≤ T_B.triDepth r1.1 r1.2.1 r1.2.2)
    (htu : T_B.HasTri u.1 u.2.1 u.2.2)
    (hc1 : inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g₁))
    (hc2 : inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g₂)) :
    T_B.HasTri r1.1 r1.2.1 r1.2.2 ∧
      inCavity sp.H_B[r1.1]! sp.H_B[r1.2.1]! sp.H_B[r1.2.2]! (sp.gapPt H g₂) := by
  have hsz_eq : sp.H_B.size = sp.origB.size := hsp.1
  have hs1 := BlueRedSplit.gap_mem_spec hsp hg1
  have hs2 := BlueRedSplit.gap_mem_spec hsp hg2
  have hch1 := BlueRedSplit.insertGap_chain hH hsp hg1
  have hch2 := BlueRedSplit.insertGap_chain hH hsp hg2
  have hsp1 := (ArcTri.cavRoot_spec (by omega) hch1 T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 r1.1 r1.2.1 r1.2.2 hr1
  have hdu1 : T_B.triDepth r1.1 r1.2.1 r1.2.2 ≤ T_B.triDepth u.1 u.2.1 u.2.2 :=
    (hsp1.2.2.1 u.1 u.2.1 u.2.2 htu hc1).2.2.2
  let k := T_B.triDepth u.1 u.2.1 u.2.2 - T_B.triDepth r1.1 r1.2.1 r1.2.2
  have hk_le2 : k ≤ T_B.triDepth u.1 u.2.1 u.2.2 - T_B.triDepth r2.1 r2.2.1 r2.2.2 :=
    Nat.sub_le_sub_left hdep _
  obtain ⟨v1, hit1, _, _, _, hveq1⟩ :=
    iterParent_mem_cav (by omega) hch1 hvt hlc hr1 htu hc1 k le_rfl
  obtain ⟨v2, hit2, htv2, hcv2, _, _⟩ :=
    iterParent_mem_cav (by omega) hch2 hvt hlc hr2 htu hc2 k hk_le2
  have hv1 : v1 = r1 := hveq1 rfl
  have hv12 : v1 = v2 := Option.some.inj (hit1.symm.trans hit2)
  rw [hv1] at hv12
  exact hv12 ▸ ⟨htv2, hcv2⟩

/-- Pure insertion sort descending by `key : ℕ → ℕ`. -/
private def sortByDesc (key : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc key x (sortByDesc key xs)
where
  insertDesc (key : ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ
    | [] => [x]
    | y :: ys => if key y ≤ key x then x :: y :: ys else y :: insertDesc key x ys

private theorem sortByDesc_perm (key : ℕ → ℕ) (L : List ℕ) : (sortByDesc key L).Perm L := by
  have hins : ∀ x ys, (sortByDesc.insertDesc key x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
      simp only [sortByDesc.insertDesc]
      split_ifs
      · exact List.Perm.refl _
      · exact (ih.cons y).trans (List.Perm.swap x y ys)
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (hins x _).trans (ih.cons x)

private theorem sortByDesc_pairwise (key : ℕ → ℕ) (L : List ℕ) :
    (sortByDesc key L).Pairwise (fun a b ↦ key b ≤ key a) := by
  have hins : ∀ x ys, ys.Pairwise (fun a b ↦ key b ≤ key a) →
      (sortByDesc.insertDesc key x ys).Pairwise (fun a b ↦ key b ≤ key a) := by
    intro x ys hpw
    induction ys with
    | nil => exact List.pairwise_singleton _ _
    | cons y ys ih =>
      simp only [sortByDesc.insertDesc]
      split_ifs with hle
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hle
        · exact le_trans ((List.pairwise_cons.mp hpw).1 z hz') hle
      · rw [List.pairwise_cons] at hpw ⊢
        refine ⟨?_, ih hpw.2⟩
        intro z hz
        have hz' : z = x ∨ z ∈ ys := by
          have hp := (sortByDesc_perm key [x]).symm
          have hmem : z ∈ sortByDesc.insertDesc key x ys := hz
          have hperm : (sortByDesc.insertDesc key x ys).Perm (x :: ys) := by
            clear ih hpw hle hz hmem hp
            induction ys with
            | nil => exact List.Perm.refl _
            | cons a as iha =>
              simp only [sortByDesc.insertDesc]
              split_ifs
              · exact List.Perm.refl _
              · exact (iha.cons a).trans (List.Perm.swap x a as)
          exact List.mem_cons.mp (hperm.subset hmem)
        rcases hz' with rfl | hys
        · omega
        · exact hpw.1 z hys
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact hins x _ ih

/-- Pure greedy disjoint-cavity selection in decreasing `cavRoot`-depth order. -/
private noncomputable def greedyDisjoint (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ →
    Point2D) :
    List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | g :: gs, acc =>
      by classical
      exact if ∃ g' ∈ acc, ∃ a b c, T_B.HasTri a b c ∧
          inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g) ∧
          inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g') then
        greedyDisjoint H_B T_B gapPt gs acc
      else
        greedyDisjoint H_B T_B gapPt gs (g :: acc)

private theorem greedyDisjoint_spec (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D)
    (key : ℕ → ℕ) :
    ∀ (xs acc : List ℕ),
      xs.Pairwise (fun a b ↦ key b ≤ key a) →
      (∀ g' ∈ acc, ∀ g ∈ xs, key g ≤ key g') →
      acc.Nodup →
      (∀ g' ∈ acc, g' ∉ xs) →
      xs.Nodup →
      (∀ g₁ ∈ acc, ∀ g₂ ∈ acc, g₁ ≠ g₂ →
        ∀ a b c, T_B.HasTri a b c →
          ¬(inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g₁) ∧
            inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g₂))) →
      let res := greedyDisjoint H_B T_B gapPt xs acc
      res.Nodup ∧ (∀ g ∈ res, g ∈ xs ∨ g ∈ acc) ∧
      (∀ g₁ ∈ res, ∀ g₂ ∈ res, g₁ ≠ g₂ →
        ∀ a b c, T_B.HasTri a b c →
          ¬(inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g₁) ∧
            inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g₂))) ∧
      (∀ g ∈ xs, g ∈ res ∨
        ∃ g' ∈ res, key g ≤ key g' ∧
          ∃ a b c, T_B.HasTri a b c ∧
            inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g) ∧
            inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g')) ∧
      (∀ g' ∈ acc, g' ∈ res) := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ _ hnd _ _ hdisj
    exact ⟨hnd, fun g hg ↦ Or.inr hg, hdisj, fun _ h ↦ by simp at h, fun _ h ↦ h⟩
  | cons g gs ih =>
    intro acc hpw hge hnd_acc hdisj_acc hnd_xs hdisj
    have hpw_gs := (List.pairwise_cons.mp hpw).2
    have hge_g := (List.pairwise_cons.mp hpw).1
    have hnd_gs := (List.nodup_cons.mp hnd_xs).2
    have hg_not_gs := (List.nodup_cons.mp hnd_xs).1
    have hg_not_acc : g ∉ acc := fun h ↦ hdisj_acc g h (List.mem_cons_self ..)
    simp only [greedyDisjoint]
    split_ifs with hconf
    · obtain ⟨g', hg'acc, a, b, c, ht, hc1, hc2⟩ := hconf
      have hrec := ih acc hpw_gs
        (fun x hx y hy ↦ hge x hx y (List.mem_cons_of_mem _ hy))
        hnd_acc (fun x hx hy ↦ hdisj_acc x hx (List.mem_cons_of_mem _ hy)) hnd_gs hdisj
      refine ⟨hrec.1, fun x hx ↦ ?_, hrec.2.2.1, ?_, hrec.2.2.2.2⟩
      · rcases hrec.2.1 x hx with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr ⟨g', hrec.2.2.2.2 g' hg'acc, hge g' hg'acc x (List.mem_cons_self ..),
            a, b, c, ht, hc1, hc2⟩
        · exact hrec.2.2.2.1 x hx'
    · push Not at hconf
      have hrec := ih (g :: acc) hpw_gs
        (fun x hx y hy ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hge_g y hy
          · exact hge x hx' y (List.mem_cons_of_mem _ hy))
        (List.nodup_cons.mpr ⟨hg_not_acc, hnd_acc⟩)
        (fun x hx hy ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hg_not_gs hy
          · exact hdisj_acc x hx' (List.mem_cons_of_mem _ hy))
        hnd_gs
        (fun g₁ hg₁ g₂ hg₂ hne a b c ht ⟨hc1, hc2⟩ ↦ by
          rcases List.mem_cons.mp hg₁ with rfl | h1' <;>
          rcases List.mem_cons.mp hg₂ with rfl | h2'
          · exact hne rfl
          · exact hconf g₂ h2' a b c ht hc1 hc2
          · exact hconf g₁ h1' a b c ht hc2 hc1
          · exact hdisj g₁ h1' g₂ h2' hne a b c ht ⟨hc1, hc2⟩)
      refine ⟨hrec.1, fun x hx ↦ ?_, hrec.2.2.1, ?_, fun x hx ↦
        hrec.2.2.2.2 x (List.mem_cons_of_mem _ hx)⟩
      · rcases hrec.2.1 x hx with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr h2'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (hrec.2.2.2.2 x (List.mem_cons_self ..))
        · exact hrec.2.2.2.1 x hx'

/-- Pure greedy 3-coloring on a list whose every element conflicts with at most 2 earlier ones. -/
private theorem exists_three_coloring_large_indep {R : ℕ → ℕ → Prop} (hRs : ∀ x y, R x y → R y x)
    (L : List ℕ) (hnd : L.Nodup)
    (hdeg2 : ∀ i (hi : i < L.length),
      ∃ a b : ℕ, ∀ j (hj : j < i), R L[j] L[i] → L[j] = a ∨ L[j] = b) :
    ∃ I₂ : List ℕ, I₂.Nodup ∧ (∀ x ∈ I₂, x ∈ L) ∧ L.length ≤ 3 * I₂.length ∧
      (∀ x ∈ I₂, ∀ y ∈ I₂, x ≠ y → ¬ R x y) := by
  classical
  -- Construct `col : ℕ → Fin 3` by induction on prefixes of `L`:
  suffices hcol : ∃ col : ℕ → Fin 3, ∀ i (hi : i < L.length), ∀ j (hj : j < i),
      R L[j] L[i] → col L[j] ≠ col L[i] by
    obtain ⟨col, hvalid⟩ := hcol
    let C0 := L.filter (fun x ↦ decide (col x = 0))
    let C1 := L.filter (fun x ↦ decide (col x = 1))
    let C2 := L.filter (fun x ↦ decide (col x = 2))
    have hsum : C0.length + C1.length + C2.length = L.length := by
      clear hvalid hdeg2 hnd
      induction L with
      | nil => simp [C0, C1, C2]
      | cons x xs ih =>
        have h012 : col x = 0 ∨ col x = 1 ∨ col x = 2 := by
          have hv := (col x).isLt
          rcases (by omega : (col x).val = 0 ∨ (col x).val = 1 ∨ (col x).val = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        dsimp only [C0, C1, C2] at ih ⊢
        rcases h012 with hc | hc | hc <;> simp [hc] <;> omega
    have hindep : ∀ c : Fin 3, ∀ x ∈ L.filter (fun z ↦ decide (col z = c)),
        ∀ y ∈ L.filter (fun z ↦ decide (col z = c)), x ≠ y → ¬ R x y := by
      intro c x hx y hy hxy hr
      obtain ⟨hxL, hxc⟩ := List.mem_filter.mp hx
      obtain ⟨hyL, hyc⟩ := List.mem_filter.mp hy
      have hxc' : col x = c := of_decide_eq_true hxc
      have hyc' : col y = c := of_decide_eq_true hyc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyL
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hvalid j hj i hij hr (hxc'.trans hyc'.symm)
      · exact hxy rfl
      · exact hvalid i hi j hji (hRs _ _ hr) (hyc'.trans hxc'.symm)
    by_cases h01 : C1.length ≤ C0.length ∧ C2.length ≤ C0.length
    · exact ⟨C0, hnd.filter _, fun _ h ↦ (List.mem_filter.mp h).1, by omega, hindep 0⟩
    · by_cases h12 : C2.length ≤ C1.length
      · exact ⟨C1, hnd.filter _, fun _ h ↦ (List.mem_filter.mp h).1, by omega, hindep 1⟩
      · exact ⟨C2, hnd.filter _, fun _ h ↦ (List.mem_filter.mp h).1, by omega, hindep 2⟩
  -- Prove prefix coloring by induction on `k ≤ L.length`:
  suffices hpref : ∀ k (hk : k ≤ L.length),
      ∃ col : ℕ → Fin 3, ∀ i (hi : i < k), ∀ j (hj : j < i),
        R (L[j]'(by omega)) (L[i]'(by omega)) →
          col (L[j]'(by omega)) ≠ col (L[i]'(by omega)) by
    exact hpref L.length le_rfl
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ ↦ 0, fun _ hi ↦ by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨col, hcol⟩ := ih (by omega)
    obtain ⟨a, b, hab⟩ := hdeg2 k (by omega)
    -- Pick a color `c : Fin 3` different from `col a` and `col b`:
    have hex_c : ∃ c : Fin 3, c ≠ col a ∧ c ≠ col b := by
      have ha_lt := (col a).isLt; have hb_lt := (col b).isLt
      by_cases h0 : (0 : Fin 3) ≠ col a ∧ (0 : Fin 3) ≠ col b
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : Fin 3) ≠ col a ∧ (1 : Fin 3) ≠ col b
        · exact ⟨1, h1⟩
        · refine ⟨2, fun h2a ↦ ?_, fun h2b ↦ ?_⟩
          · rcases (by omega : (col b).val = 0 ∨ (col b).val = 1 ∨ (col b).val = 2) with
              hb | hb | hb
            · exact h1 ⟨fun h ↦ by have := congrArg Fin.val (h.trans h2a.symm); simp at this,
                fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
            · exact h0 ⟨fun h ↦ by have := congrArg Fin.val (h.trans h2a.symm); simp at this,
                fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
            · exact h0 ⟨fun h ↦ by have := congrArg Fin.val (h.trans h2a.symm); simp at this,
                fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · rcases (by omega : (col a).val = 0 ∨ (col a).val = 1 ∨ (col a).val = 2) with
              ha | ha | ha
            · exact h1 ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
                fun h ↦ by have := congrArg Fin.val (h.trans h2b.symm); simp at this⟩
            · exact h0 ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
                fun h ↦ by have := congrArg Fin.val (h.trans h2b.symm); simp at this⟩
            · exact h0 ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
                fun h ↦ by have := congrArg Fin.val (h.trans h2b.symm); simp at this⟩
    obtain ⟨c, hca, hcb⟩ := hex_c
    refine ⟨fun x ↦ if x = L[k]'(by omega) then c else col x, ?_⟩
    intro i hi j hj hrij
    have hj_ne_k : L[j]'(by omega) ≠ L[k]'(by omega) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    by_cases hik : i = k
    · subst hik
      simp only [hj_ne_k, ↓reduceIte]
      rcases hab j hj hrij with ha' | hb'
      · rw [ha']; exact hca.symm
      · rw [hb']; exact hcb.symm
    · have hi_ne_k : L[i]'(by omega) ≠ L[k]'(by omega) := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      simp only [hj_ne_k, hi_ne_k, ↓reduceIte]
      exact hcol i (by omega) j hj hrij

/-- Sum of lengths of pairwise-disjoint `Nodup` sublists of a `Nodup` ambient list `U` is
bounded by `U.length`. -/
private theorem sum_disjoint_sublists_le {α : Type*} (U : List α)
    (f : ℕ → List α) :
    ∀ (I : List ℕ), I.Nodup →
      (∀ g ∈ I, (f g).Nodup) →
      (∀ g ∈ I, ∀ x ∈ f g, x ∈ U) →
      (∀ g₁ ∈ I, ∀ g₂ ∈ I, g₁ ≠ g₂ → ∀ x, ¬(x ∈ f g₁ ∧ x ∈ f g₂)) →
      (I.map (fun g ↦ (f g).length)).sum ≤ U.length := by
  intro I hnd hndf hsub hdisj
  have hflat_nd : (I.flatMap f).Nodup := by
    clear hsub
    induction I with
    | nil => simp
    | cons g gs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hndf g (List.mem_cons_self ..), ih hnd.2
        (fun x hx ↦ hndf x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne ↦ hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne),
        ?_⟩
      intro x hxg y hy hxy
      subst hxy
      obtain ⟨g', hg', hxg'⟩ := List.mem_flatMap.mp hy
      exact hdisj g (List.mem_cons_self ..) g' (List.mem_cons_of_mem _ hg')
        (fun h ↦ hnd.1 (h ▸ hg')) x ⟨hxg, hxg'⟩
  have hflat_sub : I.flatMap f ⊆ U := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    exact hsub g hg x hxg
  have hlen : (I.flatMap f).length = (I.map (fun g ↦ (f g).length)).sum := List.length_flatMap
  rw [← hlen]
  exact List.Nodup.length_le_of_subset hflat_nd hflat_sub

/-- **AGSS Packing Theorem (`exists_small_isolated_cavities`)**:
For any lower-left convex chain `H` of size `n ≥ 40`, its Blue-Red split
`sp = (splitBlueRedM H).ret`, and a valid locally-convex triangulation `T_B` of `sp.H_B`, either:
- (Fast Path A) at least `n / 20` Red gaps have empty cavity in `T_B`, or
- (Path B) there exists a `Nodup` subset `I_small` of non-empty-cavity Red gaps with
  `H.size ≤ 960 * I_small.length`, every `g ∈ I_small` having `|K(g)| ≤ 480`, and pairwise
  disjoint extended cavities `M(g) = K(g) ∪ {parent(h(g))}`. -/
theorem exists_small_isolated_cavities {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hn : 40 ≤ H.size)
    {T_B : ArcTri}
    (hvt : T_B.Valid (splitBlueRedM H).ret.H_B.size 0 ((splitBlueRedM H).ret.H_B.size - 1))
    (hlc : T_B.LocallyConvex (splitBlueRedM H).ret.H_B) :
    let sp := (splitBlueRedM H).ret
    let isNE : ℕ → Bool := fun g ↦ (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome
    let emptyList := sp.redGaps.filter (fun g ↦ !isNE g)
    let neList := sp.redGaps.filter isNE
    H.size ≤ 20 * emptyList.length ∨
    ∃ I_small : List ℕ,
      I_small.Nodup ∧
      (∀ g ∈ I_small, g ∈ neList) ∧
      H.size ≤ 960 * I_small.length ∧
      (∀ g ∈ I_small, (T_B.cavList sp.H_B (sp.gapPt H g)).length ≤ 480) ∧
      (∀ g₁ ∈ I_small, ∀ g₂ ∈ I_small, g₁ ≠ g₂ →
        ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
               T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u)) := by
  dsimp only
  have hsp0 : (splitBlueRedM H).ret.Valid H := BlueRedSplit.valid_of_splitBlueRedM hH hn
  have hsplit_spec := splitBlueRedM_spec hH hn
  dsimp only at hsplit_spec
  have hgood0 := hsplit_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T_B hvt hlc
  generalize hsp_eq : (splitBlueRedM H).ret = sp at hvt hlc hsp0 hgood0 ⊢
  clear hsp_eq hsplit_spec
  have hsp : sp.Valid H := hsp0
  have hsz_HB : sp.H_B.size = sp.origB.size := hsp.1
  have hgood_bound : H.size - 4 + 4 * badCavPairs sp.H_B T_B (sp.gapPt H) sp.redGaps ≤
      4 * sp.redGaps.length := hgood0
  set isNE : ℕ → Bool := fun g ↦ (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome
  set emptyList := sp.redGaps.filter (fun g ↦ !isNE g)
  set neList := sp.redGaps.filter isNE
  by_cases hfast : H.size ≤ 20 * emptyList.length
  · exact Or.inl hfast
  · right
    -- Step 1: `H.size + 10 * badCavPairs neList ≤ 10 * neList.length`
    have hfil := badCavPairs_filter_bound sp.H_B T_B (sp.gapPt H) isNE sp.redGaps
    have hne_good : H.size + 10 * badCavPairs sp.H_B T_B (sp.gapPt H) neList ≤
        10 * neList.length := by
      have h1 : H.size - 4 + 4 * badCavPairs sp.H_B T_B (sp.gapPt H) sp.redGaps ≤
          4 * sp.redGaps.length := hgood_bound
      change neList.length + badCavPairs sp.H_B T_B (sp.gapPt H) sp.redGaps +
          2 * emptyList.length ≥ sp.redGaps.length +
          badCavPairs sp.H_B T_B (sp.gapPt H) neList at hfil
      omega
    -- Step 2: Greedy disjoint-cavity subset `I ⊆ neList` in decreasing `cavRoot`-depth order
    let rDepth : ℕ → ℕ := fun g ↦
      match T_B.cavRoot sp.H_B (sp.gapPt H g) g with
      | none => 0
      | some (a, b, c) => T_B.triDepth a b c
    let neSorted := sortByDesc rDepth neList
    have hne_nd : neList.Nodup :=
      (hsp.2.2.2.2.2.2.2.2.2.2.2.2.imp (fun h ↦ h.ne)).filter _
    have hperm := sortByDesc_perm rDepth neList
    have hns_nd : neSorted.Nodup := hperm.nodup_iff.mpr hne_nd
    have hns_pw := sortByDesc_pairwise rDepth neList
    let I := greedyDisjoint sp.H_B T_B (sp.gapPt H) neSorted []
    have hI := greedyDisjoint_spec sp.H_B T_B (sp.gapPt H) rDepth neSorted [] hns_pw
      (fun _ h ↦ by simp at h) List.nodup_nil (fun _ h ↦ by simp at h) hns_nd
      (fun _ h ↦ by simp at h)
    dsimp only at hI
    have hI_mem_ne : ∀ g ∈ I, g ∈ neList := fun g hg ↦
      (hperm.subset ((hI.2.1 g hg).resolve_right (by simp)))
    have hne_mem_red : ∀ g ∈ neList, g ∈ sp.redGaps := fun g hg ↦ (List.mem_filter.mp hg).1
    have hne_some : ∀ g ∈ neList, ∃ r, T_B.cavRoot sp.H_B (sp.gapPt H g) g = some r := by
      intro g hg
      have hs : isNE g = true := (List.mem_filter.mp hg).2
      cases hcr : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
      | none => simp [isNE, hcr] at hs
      | some r => exact ⟨r, rfl⟩
    -- Step 3: `W := I.map (root of g)` hits EVERY cavity of `neList` -> `H.size ≤ 160 * I.length`
    let getRoot : ℕ → ℕ × ℕ × ℕ := fun g ↦
      (T_B.cavRoot sp.H_B (sp.gapPt H g) g).getD (0, 0, 0)
    let W := I.map getRoot
    have hW_hit : ∀ g ∈ neList, ∃ w ∈ W, T_B.HasTri w.1 w.2.1 w.2.2 ∧
        inCavity sp.H_B[w.1]! sp.H_B[w.2.1]! sp.H_B[w.2.2]! (sp.gapPt H g) := by
      intro g hg
      have hg_ns : g ∈ neSorted := hperm.symm.subset hg
      rcases hI.2.2.2.1 g hg_ns with hgI | ⟨g', hg'I, hdep_le, a, b, c, ht, hc1, hc2⟩
      · obtain ⟨r, hr⟩ := hne_some g hg
        have hgs := BlueRedSplit.gap_mem_spec hsp (hne_mem_red g hg)
        have hch := BlueRedSplit.insertGap_chain hH hsp (hne_mem_red g hg)
        have hsp_r := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
          (Nat.zero_le _) (by omega)).2 r.1 r.2.1 r.2.2 hr
        exact ⟨getRoot g, List.mem_map.mpr ⟨g, hgI, rfl⟩,
          by simpa [getRoot, hr] using hsp_r.1, by simpa [getRoot, hr] using hsp_r.2.1⟩
      · obtain ⟨r, hr⟩ := hne_some g hg
        obtain ⟨r', hr'⟩ := hne_some g' (hI_mem_ne g' hg'I)
        have hdep' : T_B.triDepth r.1 r.2.1 r.2.2 ≤ T_B.triDepth r'.1 r'.2.1 r'.2.2 := by
          simpa [rDepth, hr, hr'] using hdep_le
        have hhit_r' := cavRoot_mem_other_of_intersect hH hsp hvt hlc
          (hne_mem_red g' (hI_mem_ne g' hg'I)) (hne_mem_red g hg) (u := (a, b, c))
          hr' hr hdep' ht hc2 hc1
        exact ⟨getRoot g', List.mem_map.mpr ⟨g', hg'I, rfl⟩,
          by simpa [getRoot, hr'] using hhit_r'.1, by simpa [getRoot, hr'] using hhit_r'.2⟩
    have hhit_bnd := hitting_set_card_bound hH hsp hvt hlc
      (hsp.2.2.2.2.2.2.2.2.2.2.2.2.filter _) hne_mem_red hW_hit
    change neList.length ≤ 16 * W.length + badCavPairs sp.H_B T_B (sp.gapPt H) neList at hhit_bnd
    have hW_len : W.length = I.length := List.length_map _
    have hI_size : H.size ≤ 160 * I.length := by omega
    -- Step 4: Top-down 3-coloring of `I` in increasing `rDepth` order -> `I₂` with `480 * |I₂| ≥ n`
    let I_inc := (sortByDesc rDepth I).reverse
    have hI_inc_perm : I_inc.Perm I :=
      (List.reverse_perm _).trans (sortByDesc_perm rDepth I)
    have hI_inc_nd : I_inc.Nodup := hI_inc_perm.nodup_iff.mpr hI.1
    have hI_inc_pw : I_inc.Pairwise (fun a b ↦ rDepth a ≤ rDepth b) := by
      rw [List.pairwise_reverse]
      exact sortByDesc_pairwise rDepth I
    let extConf : ℕ → ℕ → Prop := fun g₁ g₂ ↦
      ∃ u, T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
           T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u
    have hdeg2 : ∀ i (hi : i < I_inc.length),
        ∃ a b : ℕ, ∀ j (hj : j < i), extConf I_inc[j] I_inc[i] →
          I_inc[j] = a ∨ I_inc[j] = b := by
      intro i hi
      set gi := I_inc[i]
      have hgi_I : gi ∈ I := hI_inc_perm.subset (List.getElem_mem hi)
      have hgi_ne : gi ∈ neList := hI_mem_ne gi hgi_I
      obtain ⟨ri, hri⟩ := hne_some gi hgi_ne
      -- Two possible conflict sources for `j < i`:
      -- (1) `parent(ri) ∈ K(gj)` (at most 1 `gj ∈ I`, since cavities of `I` are pairwise disjoint!)
      -- (2) `parent(rj) = parent(ri)` (at most 1 `gj ≠ gi`, since `parent(ri)` has ≤ 2 children!)
      classical
      let c1 : ℕ :=
        match T_B.triParent ri.1 ri.2.1 ri.2.2 with
        | none => 0
        | some pi =>
            (I.find? (fun g ↦ decide (T_B.HasTri pi.1 pi.2.1 pi.2.2 ∧
              inCavity sp.H_B[pi.1]! sp.H_B[pi.2.1]! sp.H_B[pi.2.2]! (sp.gapPt H g)))).getD 0
      let c2 : ℕ :=
        match T_B.triParent ri.1 ri.2.1 ri.2.2 with
        | none => 0
        | some pi =>
            (I.find? (fun g ↦ decide (g ≠ gi ∧
              ∃ r, T_B.cavRoot sp.H_B (sp.gapPt H g) g = some r ∧
                T_B.triParent r.1 r.2.1 r.2.2 = some pi))).getD 0
      refine ⟨c1, c2, ?_⟩
      intro j hj hconf
      set gj := I_inc[j]'(by omega)
      have hgj_I : gj ∈ I := hI_inc_perm.subset (List.getElem_mem (by omega))
      have hgj_ne : gj ∈ neList := hI_mem_ne gj hgj_I
      have hne_ij : gj ≠ gi := by
        intro heq; have := (List.Nodup.getElem_inj_iff hI_inc_nd).mp heq; omega
      have hdep_ji : rDepth gj ≤ rDepth gi :=
        List.pairwise_iff_getElem.mp hI_inc_pw j i (by omega) hi hj
      obtain ⟨rj, hrj⟩ := hne_some gj hgj_ne
      have hgs_i := BlueRedSplit.gap_mem_spec hsp (hne_mem_red gi hgi_ne)
      have hch_i := BlueRedSplit.insertGap_chain hH hsp (hne_mem_red gi hgi_ne)
      have hsp_i := (ArcTri.cavRoot_spec (by omega) hch_i T_B 0 (sp.H_B.size - 1) hvt hlc
        (Nat.zero_le _) (by omega)).2 ri.1 ri.2.1 ri.2.2 hri
      have hgs_j := BlueRedSplit.gap_mem_spec hsp (hne_mem_red gj hgj_ne)
      have hch_j := BlueRedSplit.insertGap_chain hH hsp (hne_mem_red gj hgj_ne)
      have hsp_j := (ArcTri.cavRoot_spec (by omega) hch_j T_B 0 (sp.H_B.size - 1) hvt hlc
        (Nat.zero_le _) (by omega)).2 rj.1 rj.2.1 rj.2.2 hrj
      obtain ⟨u, hu_j, hu_i⟩ := hconf
      rcases hu_j with ⟨htuj, hcuj⟩ | ⟨rja, rjb, rjc, hrj', hpj⟩
      · rcases hu_i with ⟨htui, hcui⟩ | ⟨ria, rib, ric, hri', hpi⟩
        · exact (hI.2.2.1 gj hgj_I gi hgi_I hne_ij u.1 u.2.1 u.2.2 htuj ⟨hcuj, hcui⟩).elim
        · -- `u = parent(ri)` and `u ∈ K(gj)`: so `gj = c1`!
          have hri_eq : (ria, rib, ric) = ri := Option.some.inj (hri'.symm.trans hri)
          have hri1 : ria = ri.1 := congrArg Prod.fst hri_eq
          have hri2 : rib = ri.2.1 := congrArg (fun x ↦ x.2.1) hri_eq
          have hri3 : ric = ri.2.2 := congrArg (fun x ↦ x.2.2) hri_eq
          rw [hri1, hri2, hri3] at hpi
          left
          have hpi_ht := (triParent_depth_spec hvt hsp_i.1 hpi).1
          have hpred_gj : decide (T_B.HasTri u.1 u.2.1 u.2.2 ∧
              inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H gj)) = true :=
            decide_eq_true ⟨htuj, hcuj⟩
          cases hfind : I.find? (fun g ↦ decide (T_B.HasTri u.1 u.2.1 u.2.2 ∧
              inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g))) with
          | none =>
            have := List.find?_eq_none.mp hfind gj hgj_I
            rw [hpred_gj] at this; simp at this
          | some g0 =>
            have hg0_I := List.mem_of_find?_eq_some hfind
            have hg0_p : T_B.HasTri u.1 u.2.1 u.2.2 ∧
                inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g0) :=
              of_decide_eq_true (by simpa using List.find?_some hfind)
            have heq : gj = g0 := by
              by_contra hne0
              exact hI.2.2.1 gj hgj_I g0 hg0_I hne0 u.1 u.2.1 u.2.2 htuj ⟨hcuj, hg0_p.2⟩
            dsimp only [c1]; rw [hpi]; dsimp only; rw [hfind, heq]; rfl
      · rcases hu_i with ⟨htui, hcui⟩ | ⟨ria, rib, ric, hri', hpi⟩
        · -- `u = parent(rj)` and `u ∈ K(gi)`:
          -- impossible since `depth(parent(rj)) < depth(rj) ≤ depth(ri) ≤ depth(u)`.
          have hrj_eq : (rja, rjb, rjc) = rj := Option.some.inj (hrj'.symm.trans hrj)
          have hrj1 : rja = rj.1 := congrArg Prod.fst hrj_eq
          have hrj2 : rjb = rj.2.1 := congrArg (fun x ↦ x.2.1) hrj_eq
          have hrj3 : rjc = rj.2.2 := congrArg (fun x ↦ x.2.2) hrj_eq
          rw [hrj1, hrj2, hrj3] at hpj
          rcases u with ⟨ua, ub, uc⟩
          have hdu_par := (triParent_depth_spec hvt hsp_j.1 hpj).2
          have hdu_i := (hsp_i.2.2.1 ua ub uc htui hcui).2.2.2
          have hdep_ji' : T_B.triDepth rj.1 rj.2.1 rj.2.2 ≤ T_B.triDepth ri.1 ri.2.1 ri.2.2 := by
            rcases ri with ⟨_, _, _⟩; rcases rj with ⟨_, _, _⟩
            simpa [rDepth, hri, hrj] using hdep_ji
          omega
        · -- `parent(rj) = parent(ri) = u`: so `gj = c2`!
          have hrj_eq : (rja, rjb, rjc) = rj := Option.some.inj (hrj'.symm.trans hrj)
          have hri_eq : (ria, rib, ric) = ri := Option.some.inj (hri'.symm.trans hri)
          have hrj1 : rja = rj.1 := congrArg Prod.fst hrj_eq
          have hrj2 : rjb = rj.2.1 := congrArg (fun x ↦ x.2.1) hrj_eq
          have hrj3 : rjc = rj.2.2 := congrArg (fun x ↦ x.2.2) hrj_eq
          have hri1 : ria = ri.1 := congrArg Prod.fst hri_eq
          have hri2 : rib = ri.2.1 := congrArg (fun x ↦ x.2.1) hri_eq
          have hri3 : ric = ri.2.2 := congrArg (fun x ↦ x.2.2) hri_eq
          rw [hrj1, hrj2, hrj3] at hpj; rw [hri1, hri2, hri3] at hpi
          right
          have hpred_gj : decide (gj ≠ gi ∧
              ∃ r, T_B.cavRoot sp.H_B (sp.gapPt H gj) gj = some r ∧
                T_B.triParent r.1 r.2.1 r.2.2 = some u) = true :=
            decide_eq_true ⟨hne_ij, rj, hrj, hpj⟩
          cases hfind : I.find? (fun g ↦ decide (g ≠ gi ∧
              ∃ r, T_B.cavRoot sp.H_B (sp.gapPt H g) g = some r ∧
                T_B.triParent r.1 r.2.1 r.2.2 = some u)) with
          | none =>
            have := List.find?_eq_none.mp hfind gj hgj_I
            rw [hpred_gj] at this; simp at this
          | some g0 =>
            have hg0_I := List.mem_of_find?_eq_some hfind
            obtain ⟨hg0_ne, r0, hr0, hp0⟩ : g0 ≠ gi ∧
                ∃ r, T_B.cavRoot sp.H_B (sp.gapPt H g0) g0 = some r ∧
                  T_B.triParent r.1 r.2.1 r.2.2 = some u :=
              of_decide_eq_true (by simpa using List.find?_some hfind)
            have hgs_0 := BlueRedSplit.gap_mem_spec hsp (hne_mem_red g0 (hI_mem_ne g0 hg0_I))
            have hch_0 := BlueRedSplit.insertGap_chain hH hsp (hne_mem_red g0 (hI_mem_ne g0 hg0_I))
            have hsp_0 := (ArcTri.cavRoot_spec (by omega) hch_0 T_B 0 (sp.H_B.size - 1) hvt hlc
              (Nat.zero_le _) (by omega)).2 r0.1 r0.2.1 r0.2.2 hr0
            have hne_ri_rj : ri ≠ rj := fun heq ↦
              hI.2.2.1 gj hgj_I gi hgi_I hne_ij ri.1 ri.2.1 ri.2.2 hsp_i.1
                ⟨heq ▸ hsp_j.2.1, hsp_i.2.1⟩
            have hne_ri_r0 : ri ≠ r0 := fun heq ↦
              hI.2.2.1 g0 hg0_I gi hgi_I hg0_ne ri.1 ri.2.1 ri.2.2 hsp_i.1
                ⟨heq ▸ hsp_0.2.1, hsp_i.2.1⟩
            have htri3 := triParent_at_most_two_children hvt u ri rj r0
              hsp_i.1 hpi hsp_j.1 hpj hsp_0.1 hp0
            have hrj_eq_r0 : rj = r0 := by
              rcases htri3 with h1 | h2 | h3
              · exact (hne_ri_rj h1).elim
              · exact (hne_ri_r0 h2).elim
              · exact h3
            have heq : gj = g0 := by
              by_contra hne0
              exact hI.2.2.1 gj hgj_I g0 hg0_I hne0 rj.1 rj.2.1 rj.2.2 hsp_j.1
                ⟨hsp_j.2.1, hrj_eq_r0 ▸ hsp_0.2.1⟩
            dsimp only [c2]; rw [hpi]; dsimp only; rw [hfind, heq]; rfl
    obtain ⟨I₂, hI2_nd, hI2_sub, hI2_len, hI2_disj⟩ :=
      exists_three_coloring_large_indep (R := extConf) (fun _ _ ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩)
        I_inc hI_inc_nd hdeg2
    have hI2_mem_I : ∀ g ∈ I₂, g ∈ I := fun g hg ↦ hI_inc_perm.subset (hI2_sub g hg)
    have hI2_size : H.size ≤ 480 * I₂.length := by
      have hlen_eq : I_inc.length = I.length := hI_inc_perm.length_eq
      omega
    -- Step 5: Markov bound `|K(g)| ≤ 480` on `I₂` -> `960 * I_small.length ≥ H.size`
    let I_small := I₂.filter (fun g ↦ decide ((T_B.cavList sp.H_B (sp.gapPt H g)).length ≤ 480))
    let I_big := I₂.filter (fun g ↦ !decide ((T_B.cavList sp.H_B (sp.gapPt H g)).length ≤ 480))
    have hpart_len : I_small.length + I_big.length = I₂.length := by
      have haux : ∀ (p : ℕ → Bool) (L : List ℕ),
          (L.filter p).length + (L.filter (fun g ↦ !p g)).length = L.length := by
        intro p L
        induction L with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
      exact haux _ I₂
    have hsum_le : (I_big.map (fun g ↦ (T_B.cavList sp.H_B (sp.gapPt H g)).length)).sum ≤
        T_B.triList.length := by
      apply sum_disjoint_sublists_le T_B.triList (fun g ↦ T_B.cavList sp.H_B (sp.gapPt H g))
        I_big (hI2_nd.filter _)
      · intro g _; exact (ArcTri.triList_nodup hvt).filter _
      · intro g _ x hx; exact (List.mem_filter.mp hx).1
      · intro g₁ hg₁ g₂ hg₂ hne x ⟨hx1, hx2⟩
        rw [ArcTri.mem_cavList_iff] at hx1 hx2
        exact hI.2.2.1 g₁ (hI2_mem_I g₁ (List.mem_filter.mp hg₁).1)
          g₂ (hI2_mem_I g₂ (List.mem_filter.mp hg₂).1) hne x.1 x.2.1 x.2.2 hx1.1 ⟨hx1.2, hx2.2⟩
    have hbig_lb : 481 * I_big.length ≤
        (I_big.map (fun g ↦ (T_B.cavList sp.H_B (sp.gapPt H g)).length)).sum := by
      have hge : ∀ g ∈ I_big, 481 ≤ (T_B.cavList sp.H_B (sp.gapPt H g)).length := by
        intro g hg
        have hnot := (List.mem_filter.mp hg).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnot
        omega
      have haux : ∀ (L : List ℕ), (∀ g ∈ L, 481 ≤ (T_B.cavList sp.H_B (sp.gapPt H g)).length) →
          481 * L.length ≤ (L.map (fun g ↦ (T_B.cavList sp.H_B (sp.gapPt H g)).length)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons g gs ih =>
          intro hL
          have h1 := hL g (List.mem_cons_self ..)
          have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
          omega
      exact haux I_big hge
    have hnumTris : T_B.triList.length = sp.H_B.size - 2 := by
      rw [ArcTri.triList_length, ArcTri.numTris_eq hvt]; omega
    have hsmall_size : H.size ≤ 960 * I_small.length := by
      have hB2 := hsp.2.2.1
      omega
    refine ⟨I_small, hI2_nd.filter _, ?_, hsmall_size, ?_, ?_⟩
    · intro g hg; exact hI_mem_ne g (hI2_mem_I g (List.mem_filter.mp hg).1)
    · intro g hg; exact of_decide_eq_true (List.mem_filter.mp hg).2
    · intro g₁ hg₁ g₂ hg₂ hne u ⟨h1, h2⟩
      exact hI2_disj g₁ (List.mem_filter.mp hg₁).1 g₂ (List.mem_filter.mp hg₂).1 hne ⟨u, h1, h2⟩

end

end Papers.arxiv_2007_08123
