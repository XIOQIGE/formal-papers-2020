module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02009.HerzSpaces

/-!
# Banach Spaces for Homogeneous $p$-Adic Herz and Morrey-Herz Spaces

This module packages `padicVecHaar`-a.e. equivalence classes of functions with finite
$\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ and $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$
norms into genuine normed vector spaces and Banach spaces (`PadicHomHerzSpace` and
`PadicMorreyHerzSpace`) for $1 \le r, q$ and $n \ge 1$, together with the isometric linear
equivalence $M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) \simeq_{\mathrm{li}}
\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ (`padicMorreyHerzZeroLamEquiv`).

## Main declarations

* `Papers.arxiv_2003_02009.PadicHomHerzSpace`: Banach space of $\dot{K}^{\alpha, r}_q$ functions
  modulo `padicVecHaar`-a.e. equality.
* `Papers.arxiv_2003_02009.PadicMorreyHerzSpace`: Banach space of
  $M\dot{K}^{\alpha, \lambda}_{r, q}$ functions modulo `padicVecHaar`-a.e. equality.
* `Papers.arxiv_2003_02009.padicMorreyHerzZeroLamEquiv`: isometric linear equivalence
  $M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) \simeq_{\mathrm{li}}
  \dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$.

## Source correspondence

* `main.tex` (Section 1, lines 84–91):
  - Definition 1.1: `PadicHomHerzSpace`
  - Definition 1.2: `PadicMorreyHerzSpace`
  - Line 91 coincidence: `padicMorreyHerzZeroLamEquiv`
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_02009

section BanachSpaces

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma exists_fast_cauchy_subseq {α : Type*} [PseudoMetricSpace α]
    {f : ℕ → α} (hf : CauchySeq f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ N m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      dist (f (φ m₁)) (f (φ m₂)) < (1 / 2 : ℝ) ^ N := by
  have h : ∀ N : ℕ, ∃ M : ℕ, ∀ m₁ m₂ : ℕ, M ≤ m₁ → M ≤ m₂ →
      dist (f m₁) (f m₂) < (1 / 2 : ℝ) ^ N := fun N ↦
    (Metric.cauchySeq_iff.mp hf ((1 / 2 : ℝ) ^ N) (by positivity)).imp fun M hM m₁ m₂ hm₁ hm₂ ↦
      hM m₁ hm₁ m₂ hm₂
  choose M hM using h
  let φ : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ (Nat.lt_succ_self (φ n)).trans_le (le_max_left _ _)
  have hM_le : ∀ N : ℕ, M N ≤ φ N
    | 0 => le_rfl
    | _ + 1 => le_max_right _ _
  refine ⟨φ, hφ_strict, fun N m₁ m₂ hm₁ hm₂ ↦ hM N (φ m₁) (φ m₂)
    ((hM_le N).trans (hφ_strict.monotone hm₁)) ((hM_le N).trans (hφ_strict.monotone hm₂))⟩

/-- The homogeneous $p$-adic Herz space $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ realized as
`padicVecHaar`-a.e. equivalence classes of real-valued measurable functions with finite
$\dot{K}^{\alpha, r}_q$ quasi-seminorm. -/
@[ext]
structure PadicHomHerzSpace (α r q : ℝ) : Type where
  /-- Underlying `padicVecHaar`-a.e. equivalence class. -/
  toAEEqFun : (Fin n → ℚ_[p]) →ₘ[padicVecHaar p n] ℝ
  /-- Membership in $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$. -/
  mem' : MemPadicHomHerz p n α r q toAEEqFun

namespace PadicHomHerzSpace

variable {p n} {α r q : ℝ}

noncomputable instance instCoeFun :
    CoeFun (PadicHomHerzSpace p n α r q) (fun _ ↦ (Fin n → ℚ_[p]) → ℝ) :=
  ⟨fun f ↦ (f.toAEEqFun : (Fin n → ℚ_[p]) → ℝ)⟩

@[ext]
theorem ext_ae {f g : PadicHomHerzSpace p n α r q} (h : f =ᵐ[padicVecHaar p n] g) : f = g :=
  PadicHomHerzSpace.ext (AEEqFun.ext h)

theorem mem (f : PadicHomHerzSpace p n α r q) : MemPadicHomHerz p n α r q f := f.mem'

theorem aestronglyMeasurable [NeZero n] (f : PadicHomHerzSpace p n α r q) :
    AEStronglyMeasurable f (padicVecHaar p n) :=
  f.mem'.aestronglyMeasurable p n

theorem eNorm_lt_top (f : PadicHomHerzSpace p n α r q) :
    padicHomHerzENorm p n α r q f < ∞ := f.mem'.2

theorem eNorm_ne_top (f : PadicHomHerzSpace p n α r q) :
    padicHomHerzENorm p n α r q f ≠ ∞ := f.eNorm_lt_top.ne

/-- Construct an element of `PadicHomHerzSpace p n α r q` from a function satisfying
`MemPadicHomHerz`. -/
noncomputable def ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicHomHerz p n α r q f) :
    PadicHomHerzSpace p n α r q :=
  ⟨AEEqFun.mk f (hf.aestronglyMeasurable p n),
    hf.congr_ae p n hr hq (AEEqFun.coeFn_mk f _).symm⟩

theorem coeFn_ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicHomHerz p n α r q f) :
    ofMem hr hq f hf =ᵐ[padicVecHaar p n] f :=
  AEEqFun.coeFn_mk f _

noncomputable instance instZero : Zero (PadicHomHerzSpace p n α r q) :=
  ⟨⟨0,
    ⟨(MemPadicHomHerz.zero p n α r q).1.1.congr (ae_restrict_of_ae AEEqFun.coeFn_zero.symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae AEEqFun.coeFn_zero)]
        exact (MemPadicHomHerz.zero p n α r q).1.2 K hK hK0⟩,
    by
      rw [padicHomHerzENorm_congr_ae p n α r q AEEqFun.coeFn_zero, padicHomHerzENorm_zero]
      exact ENNReal.zero_lt_top⟩⟩

noncomputable instance instAdd : Add (PadicHomHerzSpace p n α r q) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun,
    ⟨⟨(f.mem'.1.1.add g.mem'.1.1).congr (ae_restrict_of_ae (AEEqFun.coeFn_add _ _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add _ _))]
        exact (f.mem'.add p n g.mem').1.2 K hK hK0⟩,
      by
        rw [padicHomHerzENorm_congr_ae p n α r q (AEEqFun.coeFn_add _ _)]
        exact (f.mem'.add p n g.mem').2⟩⟩⟩

noncomputable instance instNeg : Neg (PadicHomHerzSpace p n α r q) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun,
    ⟨⟨f.mem'.1.1.neg.congr (ae_restrict_of_ae (AEEqFun.coeFn_neg _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_neg _))]
        exact f.mem'.neg.1.2 K hK hK0⟩,
      by
        rw [padicHomHerzENorm_congr_ae p n α r q (AEEqFun.coeFn_neg _)]
        exact f.mem'.neg.2⟩⟩⟩

noncomputable instance instSub : Sub (PadicHomHerzSpace p n α r q) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun,
    ⟨⟨(f.mem'.1.1.sub g.mem'.1.1).congr (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _))]
        exact (f.mem'.sub p n g.mem').1.2 K hK hK0⟩,
      by
        rw [padicHomHerzENorm_congr_ae p n α r q (AEEqFun.coeFn_sub _ _)]
        exact (f.mem'.sub p n g.mem').2⟩⟩⟩

noncomputable instance instSMul (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 ℝ] [IsBoundedSMul 𝕜 ℝ] :
    SMul 𝕜 (PadicHomHerzSpace p n α r q) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun,
    ⟨⟨(f.mem'.1.1.const_smul c).congr (ae_restrict_of_ae (AEEqFun.coeFn_smul c _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_smul c _))]
        exact (f.mem'.const_smul p n c).1.2 K hK hK0⟩,
      by
        rw [padicHomHerzENorm_congr_ae p n α r q (AEEqFun.coeFn_smul c _)]
        exact (f.mem'.const_smul p n c).2⟩⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (PadicHomHerzSpace p n α r q) where
  add := (· + ·)
  add_assoc a b c := PadicHomHerzSpace.ext (add_assoc a.toAEEqFun b.toAEEqFun c.toAEEqFun)
  zero := 0
  zero_add a := PadicHomHerzSpace.ext (zero_add a.toAEEqFun)
  add_zero a := PadicHomHerzSpace.ext (add_zero a.toAEEqFun)
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := PadicHomHerzSpace.ext (sub_eq_add_neg a.toAEEqFun b.toAEEqFun)
  zsmul := zsmulRec
  neg_add_cancel a := PadicHomHerzSpace.ext (neg_add_cancel a.toAEEqFun)
  add_comm a b := PadicHomHerzSpace.ext (add_comm a.toAEEqFun b.toAEEqFun)

noncomputable instance instModule : Module ℝ (PadicHomHerzSpace p n α r q) :=
  Function.Injective.module ℝ
    { toFun := PadicHomHerzSpace.toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ PadicHomHerzSpace.ext h) (fun _ _ ↦ rfl)

theorem coeFn_zero :
    ((0 : PadicHomHerzSpace p n α r q) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_add (f g : PadicHomHerzSpace p n α r q) :
    ((f + g : PadicHomHerzSpace p n α r q) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f + g :=
  AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun

theorem coeFn_neg (f : PadicHomHerzSpace p n α r q) :
    ((-f : PadicHomHerzSpace p n α r q) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] -f :=
  AEEqFun.coeFn_neg f.toAEEqFun

theorem coeFn_sub (f g : PadicHomHerzSpace p n α r q) :
    ((f - g : PadicHomHerzSpace p n α r q) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f - g :=
  AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun

theorem coeFn_smul (c : ℝ) (f : PadicHomHerzSpace p n α r q) :
    ((c • f : PadicHomHerzSpace p n α r q) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      c • f :=
  AEEqFun.coeFn_smul c f.toAEEqFun

noncomputable instance instNorm : Norm (PadicHomHerzSpace p n α r q) :=
  ⟨fun f ↦ (padicHomHerzENorm p n α r q f).toReal⟩

theorem norm_def (f : PadicHomHerzSpace p n α r q) :
    ‖f‖ = (padicHomHerzENorm p n α r q f).toReal := rfl

theorem enorm_eq_padicHomHerzENorm (f : PadicHomHerzSpace p n α r q) :
    ENNReal.ofReal ‖f‖ = padicHomHerzENorm p n α r q f :=
  ENNReal.ofReal_toReal f.eNorm_ne_top

@[simp]
theorem norm_ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicHomHerz p n α r q f) :
    ‖ofMem hr hq f hf‖ = (padicHomHerzENorm p n α r q f).toReal := by
  rw [norm_def, padicHomHerzENorm_congr_ae p n α r q (coeFn_ofMem hr hq f hf)]

private lemma norm_add_le_aux [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (f g : PadicHomHerzSpace p n α r q) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add f.eNorm_ne_top g.eNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.eNorm_ne_top, g.eNorm_ne_top⟩) ?_
  rw [padicHomHerzENorm_congr_ae p n α r q (coeFn_add f g)]
  exact padicHomHerzENorm_add_le p n α Fact.out Fact.out f g

private lemma norm_neg_aux (f : PadicHomHerzSpace p n α r q) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, padicHomHerzENorm_congr_ae p n α r q (coeFn_neg f),
    padicHomHerzENorm_neg]

noncomputable instance instNormedAddCommGroup [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    NormedAddCommGroup (PadicHomHerzSpace p n α r q) :=
  { instNorm, instAddCommGroup with
    dist := fun f g ↦ ‖-f + g‖
    dist_self := fun f ↦ by
      rw [neg_add_cancel, norm_def, padicHomHerzENorm_congr_ae p n α r q
        (coeFn_zero (p := p) (n := n) (α := α) (r := r) (q := q)),
        padicHomHerzENorm_zero, ENNReal.toReal_zero]
    dist_comm := fun f g ↦ by
      rw [← norm_neg_aux (-f + g), neg_add, neg_neg, add_comm]
    dist_triangle := fun f g h ↦ by
      calc ‖-f + h‖
        _ = ‖(-f + g) + (-g + h)‖ := by
            rw [add_assoc, ← add_assoc g (-g) h, add_neg_cancel, zero_add]
        _ ≤ ‖-f + g‖ + ‖-g + h‖ := norm_add_le_aux _ _
    eq_of_dist_eq_zero := fun {f g} hfg ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
      have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
      rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (-f + g).eNorm_ne_top,
        padicHomHerzENorm_eq_zero_iff p n α hr0 hq0] at hfg
      exact neg_add_eq_zero.mp (ext_ae (hfg.trans
        (coeFn_zero (p := p) (n := n) (α := α) (r := r) (q := q)).symm))
    dist_eq := fun _ _ ↦ rfl }

noncomputable instance instNormedSpace [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    NormedSpace ℝ (PadicHomHerzSpace p n α r q) :=
  { instModule with
    norm_smul_le := fun c f ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
      change ‖c • f‖ ≤ ‖c‖ * ‖f‖
      rw [norm_def, norm_def, padicHomHerzENorm_congr_ae p n α r q (coeFn_smul c f),
        padicHomHerzENorm_const_smul p n α hr0 q c f, ENNReal.toReal_mul, ← ofReal_norm c,
        ENNReal.toReal_ofReal (norm_nonneg c)] }

instance instCompleteSpace [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    CompleteSpace (PadicHomHerzSpace p n α r q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hr : (1 : ℝ) ≤ r := Fact.out
  have hq : (1 : ℝ) ≤ q := Fact.out
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨φ, hφ_mono, hφ_cau⟩ := exists_fast_cauchy_subseq hf
  obtain ⟨g_lim, hg_mem, hg_tend⟩ := cauchy_complete_padicHomHerzENorm p n α hr hq
    (f := fun m ↦ (f (φ m) : (Fin n → ℚ_[p]) → ℝ)) (fun m ↦ (f (φ m)).mem)
    (B := fun m ↦ (1 / 2 : ℝ≥0∞) ^ m) (tsum_geometric_lt_top.mpr (by norm_num)).ne
    (fun N m₁ m₂ hm₁ hm₂ ↦ by
      have hdist : dist (f (φ m₁)) (f (φ m₂)) < (1 / 2) ^ N := hφ_cau N m₁ m₂ hm₁ hm₂
      have hsub : padicHomHerzENorm p n α r q
          ((f (φ m₁) : (Fin n → ℚ_[p]) → ℝ) - (f (φ m₂) : (Fin n → ℚ_[p]) → ℝ)) =
          ENNReal.ofReal (dist (f (φ m₁)) (f (φ m₂))) := by
        rw [dist_eq_norm, norm_def, ENNReal.ofReal_toReal (f (φ m₁) - f (φ m₂)).eNorm_ne_top]
        exact (padicHomHerzENorm_congr_ae p n α r q (coeFn_sub _ _)).symm
      rw [hsub]
      calc ENNReal.ofReal (dist (f (φ m₁)) (f (φ m₂)))
        _ < ENNReal.ofReal ((1 / 2) ^ N) :=
            ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hdist
        _ = (1 / 2 : ℝ≥0∞) ^ N := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
              ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
  let x : PadicHomHerzSpace p n α r q := ofMem hr0 hq0 g_lim hg_mem
  have hx_tend : Tendsto (fun m ↦ f (φ m)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hnorm_eq : ∀ m, dist (f (φ m)) x =
        (padicHomHerzENorm p n α r q ((f (φ m) : (Fin n → ℚ_[p]) → ℝ) - g_lim)).toReal := by
      intro m
      rw [dist_eq_norm, norm_def]
      congr 1
      exact padicHomHerzENorm_congr_ae p n α r q
        ((coeFn_sub (f (φ m)) x).trans (EventuallyEq.rfl.sub (coeFn_ofMem hr0 hq0 g_lim hg_mem)))
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_tend
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hf hφ_mono.tendsto_atTop hx_tend⟩

end PadicHomHerzSpace

/-- The homogeneous $p$-adic Morrey-Herz space $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$
realized as `padicVecHaar`-a.e. equivalence classes of real-valued measurable functions with
finite $M\dot{K}^{\alpha, \lambda}_{r, q}$ quasi-seminorm. -/
@[ext]
structure PadicMorreyHerzSpace (α r q lam : ℝ) : Type where
  /-- Underlying `padicVecHaar`-a.e. equivalence class. -/
  toAEEqFun : (Fin n → ℚ_[p]) →ₘ[padicVecHaar p n] ℝ
  /-- Membership in $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$. -/
  mem' : MemPadicMorreyHerz p n α r q lam toAEEqFun

namespace PadicMorreyHerzSpace

variable {p n} {α r q lam : ℝ}

noncomputable instance instCoeFun :
    CoeFun (PadicMorreyHerzSpace p n α r q lam) (fun _ ↦ (Fin n → ℚ_[p]) → ℝ) :=
  ⟨fun f ↦ (f.toAEEqFun : (Fin n → ℚ_[p]) → ℝ)⟩

@[ext]
theorem ext_ae {f g : PadicMorreyHerzSpace p n α r q lam} (h : f =ᵐ[padicVecHaar p n] g) : f = g :=
  PadicMorreyHerzSpace.ext (AEEqFun.ext h)

theorem mem (f : PadicMorreyHerzSpace p n α r q lam) : MemPadicMorreyHerz p n α r q lam f := f.mem'

theorem aestronglyMeasurable [NeZero n] (f : PadicMorreyHerzSpace p n α r q lam) :
    AEStronglyMeasurable f (padicVecHaar p n) :=
  f.mem'.aestronglyMeasurable p n

theorem eNorm_lt_top (f : PadicMorreyHerzSpace p n α r q lam) :
    padicMorreyHerzENorm p n α r q lam f < ∞ := f.mem'.2

theorem eNorm_ne_top (f : PadicMorreyHerzSpace p n α r q lam) :
    padicMorreyHerzENorm p n α r q lam f ≠ ∞ := f.eNorm_lt_top.ne

/-- Construct an element of `PadicMorreyHerzSpace p n α r q lam` from a function satisfying
`MemPadicMorreyHerz`. -/
noncomputable def ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicMorreyHerz p n α r q lam f) :
    PadicMorreyHerzSpace p n α r q lam :=
  ⟨AEEqFun.mk f (hf.aestronglyMeasurable p n),
    hf.congr_ae p n hr hq (AEEqFun.coeFn_mk f _).symm⟩

theorem coeFn_ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicMorreyHerz p n α r q lam f) :
    ofMem hr hq f hf =ᵐ[padicVecHaar p n] f :=
  AEEqFun.coeFn_mk f _

noncomputable instance instZero : Zero (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨⟨0,
    ⟨(MemPadicMorreyHerz.zero p n α r q lam).1.1.congr (ae_restrict_of_ae AEEqFun.coeFn_zero.symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae AEEqFun.coeFn_zero)]
        exact (MemPadicMorreyHerz.zero p n α r q lam).1.2 K hK hK0⟩,
    by
      rw [padicMorreyHerzENorm_congr_ae p n α r q lam AEEqFun.coeFn_zero,
        padicMorreyHerzENorm_zero]
      exact ENNReal.zero_lt_top⟩⟩

noncomputable instance instAdd : Add (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun,
    ⟨⟨(f.mem'.1.1.add g.mem'.1.1).congr (ae_restrict_of_ae (AEEqFun.coeFn_add _ _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add _ _))]
        exact (f.mem'.add p n g.mem').1.2 K hK hK0⟩,
      by
        rw [padicMorreyHerzENorm_congr_ae p n α r q lam (AEEqFun.coeFn_add _ _)]
        exact (f.mem'.add p n g.mem').2⟩⟩⟩

noncomputable instance instNeg : Neg (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun,
    ⟨⟨f.mem'.1.1.neg.congr (ae_restrict_of_ae (AEEqFun.coeFn_neg _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_neg _))]
        exact f.mem'.neg.1.2 K hK hK0⟩,
      by
        rw [padicMorreyHerzENorm_congr_ae p n α r q lam (AEEqFun.coeFn_neg _)]
        exact f.mem'.neg.2⟩⟩⟩

noncomputable instance instSub : Sub (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun,
    ⟨⟨(f.mem'.1.1.sub g.mem'.1.1).congr (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _))]
        exact (f.mem'.sub p n g.mem').1.2 K hK hK0⟩,
      by
        rw [padicMorreyHerzENorm_congr_ae p n α r q lam (AEEqFun.coeFn_sub _ _)]
        exact (f.mem'.sub p n g.mem').2⟩⟩⟩

noncomputable instance instSMul (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 ℝ] [IsBoundedSMul 𝕜 ℝ] :
    SMul 𝕜 (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun,
    ⟨⟨(f.mem'.1.1.const_smul c).congr (ae_restrict_of_ae (AEEqFun.coeFn_smul c _).symm),
      fun K hK hK0 ↦ by
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_smul c _))]
        exact (f.mem'.const_smul p n c).1.2 K hK hK0⟩,
      by
        rw [padicMorreyHerzENorm_congr_ae p n α r q lam (AEEqFun.coeFn_smul c _)]
        exact (f.mem'.const_smul p n c).2⟩⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (PadicMorreyHerzSpace p n α r q lam) where
  add := (· + ·)
  add_assoc a b c := PadicMorreyHerzSpace.ext (add_assoc a.toAEEqFun b.toAEEqFun c.toAEEqFun)
  zero := 0
  zero_add a := PadicMorreyHerzSpace.ext (zero_add a.toAEEqFun)
  add_zero a := PadicMorreyHerzSpace.ext (add_zero a.toAEEqFun)
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := PadicMorreyHerzSpace.ext (sub_eq_add_neg a.toAEEqFun b.toAEEqFun)
  zsmul := zsmulRec
  neg_add_cancel a := PadicMorreyHerzSpace.ext (neg_add_cancel a.toAEEqFun)
  add_comm a b := PadicMorreyHerzSpace.ext (add_comm a.toAEEqFun b.toAEEqFun)

noncomputable instance instModule : Module ℝ (PadicMorreyHerzSpace p n α r q lam) :=
  Function.Injective.module ℝ
    { toFun := PadicMorreyHerzSpace.toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ PadicMorreyHerzSpace.ext h) (fun _ _ ↦ rfl)

theorem coeFn_zero :
    ((0 : PadicMorreyHerzSpace p n α r q lam) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_add (f g : PadicMorreyHerzSpace p n α r q lam) :
    ((f + g : PadicMorreyHerzSpace p n α r q lam) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      f + g :=
  AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun

theorem coeFn_neg (f : PadicMorreyHerzSpace p n α r q lam) :
    ((-f : PadicMorreyHerzSpace p n α r q lam) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] -f :=
  AEEqFun.coeFn_neg f.toAEEqFun

theorem coeFn_sub (f g : PadicMorreyHerzSpace p n α r q lam) :
    ((f - g : PadicMorreyHerzSpace p n α r q lam) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      f - g :=
  AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun

theorem coeFn_smul (c : ℝ) (f : PadicMorreyHerzSpace p n α r q lam) :
    ((c • f : PadicMorreyHerzSpace p n α r q lam) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      c • f :=
  AEEqFun.coeFn_smul c f.toAEEqFun

noncomputable instance instNorm : Norm (PadicMorreyHerzSpace p n α r q lam) :=
  ⟨fun f ↦ (padicMorreyHerzENorm p n α r q lam f).toReal⟩

theorem norm_def (f : PadicMorreyHerzSpace p n α r q lam) :
    ‖f‖ = (padicMorreyHerzENorm p n α r q lam f).toReal := rfl

theorem enorm_eq_padicMorreyHerzENorm (f : PadicMorreyHerzSpace p n α r q lam) :
    ENNReal.ofReal ‖f‖ = padicMorreyHerzENorm p n α r q lam f :=
  ENNReal.ofReal_toReal f.eNorm_ne_top

@[simp]
theorem norm_ofMem [NeZero n] (hr : 0 < r) (hq : 0 < q)
    (f : (Fin n → ℚ_[p]) → ℝ) (hf : MemPadicMorreyHerz p n α r q lam f) :
    ‖ofMem hr hq f hf‖ = (padicMorreyHerzENorm p n α r q lam f).toReal := by
  rw [norm_def, padicMorreyHerzENorm_congr_ae p n α r q lam (coeFn_ofMem hr hq f hf)]

private lemma norm_add_le_aux [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (f g : PadicMorreyHerzSpace p n α r q lam) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add f.eNorm_ne_top g.eNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.eNorm_ne_top, g.eNorm_ne_top⟩) ?_
  rw [padicMorreyHerzENorm_congr_ae p n α r q lam (coeFn_add f g)]
  exact padicMorreyHerzENorm_add_le p n α Fact.out Fact.out lam f g

private lemma norm_neg_aux (f : PadicMorreyHerzSpace p n α r q lam) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, padicMorreyHerzENorm_congr_ae p n α r q lam (coeFn_neg f),
    padicMorreyHerzENorm_neg]

noncomputable instance instNormedAddCommGroup [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    NormedAddCommGroup (PadicMorreyHerzSpace p n α r q lam) :=
  { instNorm, instAddCommGroup with
    dist := fun f g ↦ ‖-f + g‖
    dist_self := fun f ↦ by
      rw [neg_add_cancel, norm_def, padicMorreyHerzENorm_congr_ae p n α r q lam
        (coeFn_zero (p := p) (n := n) (α := α) (r := r) (q := q) (lam := lam)),
        padicMorreyHerzENorm_zero, ENNReal.toReal_zero]
    dist_comm := fun f g ↦ by
      rw [← norm_neg_aux (-f + g), neg_add, neg_neg, add_comm]
    dist_triangle := fun f g h ↦ by
      calc ‖-f + h‖
        _ = ‖(-f + g) + (-g + h)‖ := by
            rw [add_assoc, ← add_assoc g (-g) h, add_neg_cancel, zero_add]
        _ ≤ ‖-f + g‖ + ‖-g + h‖ := norm_add_le_aux _ _
    eq_of_dist_eq_zero := fun {f g} hfg ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
      have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
      rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (-f + g).eNorm_ne_top,
        padicMorreyHerzENorm_eq_zero_iff p n α hr0 hq0 lam] at hfg
      exact neg_add_eq_zero.mp (ext_ae (hfg.trans
        (coeFn_zero (p := p) (n := n) (α := α) (r := r) (q := q) (lam := lam)).symm))
    dist_eq := fun _ _ ↦ rfl }

noncomputable instance instNormedSpace [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    NormedSpace ℝ (PadicMorreyHerzSpace p n α r q lam) :=
  { instModule with
    norm_smul_le := fun c f ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
      change ‖c • f‖ ≤ ‖c‖ * ‖f‖
      rw [norm_def, norm_def, padicMorreyHerzENorm_congr_ae p n α r q lam (coeFn_smul c f),
        padicMorreyHerzENorm_const_smul p n α hr0 q lam c f, ENNReal.toReal_mul, ← ofReal_norm c,
        ENNReal.toReal_ofReal (norm_nonneg c)] }

instance instCompleteSpace [NeZero n] [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    CompleteSpace (PadicMorreyHerzSpace p n α r q lam) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hr : (1 : ℝ) ≤ r := Fact.out
  have hq : (1 : ℝ) ≤ q := Fact.out
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨φ, hφ_mono, hφ_cau⟩ := exists_fast_cauchy_subseq hf
  obtain ⟨g_lim, hg_mem, hg_tend⟩ := cauchy_complete_padicMorreyHerzENorm p n α hr hq lam
    (f := fun m ↦ (f (φ m) : (Fin n → ℚ_[p]) → ℝ)) (fun m ↦ (f (φ m)).mem)
    (B := fun m ↦ (1 / 2 : ℝ≥0∞) ^ m) (tsum_geometric_lt_top.mpr (by norm_num)).ne
    (fun N m₁ m₂ hm₁ hm₂ ↦ by
      have hdist : dist (f (φ m₁)) (f (φ m₂)) < (1 / 2) ^ N := hφ_cau N m₁ m₂ hm₁ hm₂
      have hsub : padicMorreyHerzENorm p n α r q lam
          ((f (φ m₁) : (Fin n → ℚ_[p]) → ℝ) - (f (φ m₂) : (Fin n → ℚ_[p]) → ℝ)) =
          ENNReal.ofReal (dist (f (φ m₁)) (f (φ m₂))) := by
        rw [dist_eq_norm, norm_def, ENNReal.ofReal_toReal (f (φ m₁) - f (φ m₂)).eNorm_ne_top]
        exact (padicMorreyHerzENorm_congr_ae p n α r q lam (coeFn_sub _ _)).symm
      rw [hsub]
      calc ENNReal.ofReal (dist (f (φ m₁)) (f (φ m₂)))
        _ < ENNReal.ofReal ((1 / 2) ^ N) :=
            ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hdist
        _ = (1 / 2 : ℝ≥0∞) ^ N := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
              ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
  let x : PadicMorreyHerzSpace p n α r q lam := ofMem hr0 hq0 g_lim hg_mem
  have hx_tend : Tendsto (fun m ↦ f (φ m)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hnorm_eq : ∀ m, dist (f (φ m)) x =
        (padicMorreyHerzENorm p n α r q lam
          ((f (φ m) : (Fin n → ℚ_[p]) → ℝ) - g_lim)).toReal := by
      intro m
      rw [dist_eq_norm, norm_def]
      congr 1
      exact padicMorreyHerzENorm_congr_ae p n α r q lam
        ((coeFn_sub (f (φ m)) x).trans (EventuallyEq.rfl.sub (coeFn_ofMem hr0 hq0 g_lim hg_mem)))
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_tend
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hf hφ_mono.tendsto_atTop hx_tend⟩

end PadicMorreyHerzSpace

/-- Canonical isometric linear equivalence
$M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) \simeq_{\mathrm{li}}
\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ at Morrey parameter $\lambda = 0$. -/
noncomputable def padicMorreyHerzZeroLamEquiv [NeZero n] (α : ℝ) {r q : ℝ}
    [Fact (1 ≤ r)] [Fact (1 ≤ q)] :
    PadicMorreyHerzSpace p n α r q 0 ≃ₗᵢ[ℝ] PadicHomHerzSpace p n α r q where
  toFun f := ⟨f.toAEEqFun, (memPadicMorreyHerz_zero_lam_iff p n α
    (zero_lt_one.trans_le Fact.out) q f.toAEEqFun).mp f.mem'⟩
  invFun f := ⟨f.toAEEqFun, (memPadicMorreyHerz_zero_lam_iff p n α
    (zero_lt_one.trans_le Fact.out) q f.toAEEqFun).mpr f.mem'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
    change (padicHomHerzENorm p n α r q (f.toAEEqFun : (Fin n → ℚ_[p]) → ℝ)).toReal =
      (padicMorreyHerzENorm p n α r q 0 (f.toAEEqFun : (Fin n → ℚ_[p]) → ℝ)).toReal
    rw [padicMorreyHerzENorm_zero_lam_eq_padicHomHerzENorm p n α hr0 q]

end BanachSpaces

end Papers.arxiv_2003_02009
