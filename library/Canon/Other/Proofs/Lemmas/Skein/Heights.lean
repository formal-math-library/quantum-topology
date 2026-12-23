import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Skein.Interval
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Affine changes of height in a thickening

On `M × (0, 1)` the affine bijection of `(0, 1)` with a subinterval gives an open embedding; two
such subintervals are joined by a smooth family, which keeps disjoint subintervals disjoint.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the open unit interval is smooth iff it is smooth as a real function. -/
theorem contMDiff_iff_val {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {f : N → openUnitInterval} :
    ContMDiff J 𝓘(ℝ) ∞ f ↔ ContMDiff J 𝓘(ℝ) ∞ (fun x => (f x : ℝ)) := by
  constructor
  · exact fun h => contMDiff_subtype_val.comp h
  · intro h x
    exact (ContMDiffWithinAt.subtypeVal_comp_iff _ f Set.univ x).1 (h x)

variable (I) in
/-- A family of affine changes of height with smooth coefficients is smooth. -/
theorem contMDiff_vertical {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (g : ℝ → openUnitInterval → openUnitInterval) (hg : ∀ s t, (g s t : ℝ) = a s * t + b s) :
    ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      (fun p : ℝ × (M × openUnitInterval) => (p.2.1, g p.1 p.2.2)) := by
  refine (contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_iff_val.2 ?_)
  simp only [hg]
  exact ((ha.contMDiff.comp contMDiff_fst).mul (contMDiff_subtype_val.comp
    (contMDiff_snd.comp contMDiff_snd))).add (hb.contMDiff.comp contMDiff_fst)

/-- A nondegenerate subinterval `(lo, hi)` of `(0, 1)`. -/
structure Subinterval where
  /-- The lower end. -/
  lo : ℝ
  /-- The upper end. -/
  hi : ℝ
  zero_le : 0 ≤ lo
  lt : lo < hi
  le_one : hi ≤ 1

namespace Subinterval

/-- The increasing affine bijection of `(0, 1)` with the subinterval. -/
def toFun (J : Subinterval) (t : openUnitInterval) : openUnitInterval :=
  ⟨J.lo + (J.hi - J.lo) * t, by
    obtain ⟨t, h0, h1⟩ := t
    have := J.zero_le; have := J.lt; have := J.le_one
    constructor <;> nlinarith⟩

theorem toFun_injective (J : Subinterval) : Function.Injective J.toFun := fun s t h => by
  have := congrArg Subtype.val h
  simp only [toFun, add_right_inj, mul_eq_mul_left_iff] at this
  exact Subtype.ext (this.resolve_right (sub_ne_zero.2 J.lt.ne'))

theorem toFun_lt_hi (J : Subinterval) (t : openUnitInterval) : (J.toFun t : ℝ) < J.hi := by
  have := t.2.2; have := J.lt
  simp only [toFun]; nlinarith

theorem lo_lt_toFun (J : Subinterval) (t : openUnitInterval) : J.lo < (J.toFun t : ℝ) := by
  have := t.2.1; have := J.lt
  simp only [toFun]; nlinarith

variable (M) in
/-- The map `(x, t) ↦ (x, J.toFun t)` of the thickening. -/
def vmap (J : Subinterval) (p : M × openUnitInterval) : M × openUnitInterval := (p.1, J.toFun p.2)

omit [TopologicalSpace M] in
theorem vmap_injective (J : Subinterval) : Function.Injective (J.vmap M) :=
  Function.injective_id.prodMap J.toFun_injective

omit [TopologicalSpace M] in
theorem disjoint_range (J K : Subinterval) (h : J.hi ≤ K.lo) :
    Disjoint (Set.range (J.vmap M)) (Set.range (K.vmap M)) := by
  rw [Set.disjoint_left]
  rintro - ⟨p, rfl⟩ ⟨q, hq⟩
  have h2 : ((K.vmap M q).2 : ℝ) = (J.vmap M p).2 := by rw [hq]
  have := J.toFun_lt_hi p.2; have := K.lo_lt_toFun q.2
  simp only [vmap] at h2; linarith

/-- The whole interval. -/
def full : Subinterval := ⟨0, 1, le_rfl, one_pos, le_rfl⟩

omit [TopologicalSpace M] in
theorem vmap_full : (full.vmap M) = id := by
  funext p
  exact Prod.ext rfl (Subtype.ext (by simp [vmap, toFun, full]))

/-- The subinterval `K` transported into `J`. -/
def comp (J K : Subinterval) : Subinterval :=
  ⟨J.lo + (J.hi - J.lo) * K.lo, J.lo + (J.hi - J.lo) * K.hi,
    by have := J.zero_le; have := J.lt; have := K.zero_le; positivity [sub_nonneg.2 J.lt.le],
    by have := J.lt; have := K.lt; nlinarith,
    by have := J.le_one; have := J.lt; have := K.le_one; nlinarith⟩

omit [TopologicalSpace M] in
theorem vmap_comp (J K : Subinterval) : (J.comp K).vmap M = J.vmap M ∘ K.vmap M := by
  funext p
  exact Prod.ext rfl (Subtype.ext (by simp only [vmap, toFun, comp, Function.comp_apply]; ring))

/-- The convex combination of two subintervals. -/
def lerp (J K : Subinterval) (σ : ℝ) (h : σ ∈ Set.Icc (0 : ℝ) 1) : Subinterval :=
  ⟨(1 - σ) * J.lo + σ * K.lo, (1 - σ) * J.hi + σ * K.hi,
    by have := J.zero_le; have := K.zero_le; nlinarith [h.1, h.2],
    by have := J.lt; have := K.lt; rcases h.1.eq_or_lt with rfl | h0 <;> nlinarith [h.2],
    by have := J.le_one; have := K.le_one; nlinarith [h.1, h.2]⟩

theorem lerp_mono {J K J' K' : Subinterval} (h : J.hi ≤ J'.lo) (h' : K.hi ≤ K'.lo) (σ : ℝ) (hσ) :
    (J.lerp K σ hσ).hi ≤ (J'.lerp K' σ hσ).lo := by
  simp only [lerp]; nlinarith [hσ.1, hσ.2]

/-- A smooth path of subintervals from `J` (at times `s ≤ 0`) to `K` (at times `1 ≤ s`). -/
def slide (J K : Subinterval) (s : ℝ) : Subinterval :=
  J.lerp K (Real.smoothTransition s) ⟨Real.smoothTransition.nonneg s,
    Real.smoothTransition.le_one s⟩

theorem slide_of_nonpos (J K : Subinterval) {s : ℝ} (h : s ≤ 0) : J.slide K s = J := by
  simp [slide, lerp, Real.smoothTransition.zero_of_nonpos h]

theorem slide_of_one_le (J K : Subinterval) {s : ℝ} (h : 1 ≤ s) : J.slide K s = K := by
  simp [slide, lerp, Real.smoothTransition.one_of_one_le h]

variable (I) in
theorem contMDiff_slide (J K : Subinterval) :
    ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      (fun p : ℝ × (M × openUnitInterval) => (J.slide K p.1).vmap M p.2) := by
  refine contMDiff_vertical I (a := fun s => ((J.slide K s).hi - (J.slide K s).lo))
    (b := fun s => (J.slide K s).lo) ?_ ?_ (fun s => (J.slide K s).toFun)
    (fun s t => by simp only [toFun]; ring)
  all_goals
    simp only [slide, lerp]
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop



variable (I) in
theorem contMDiff_vmap (J : Subinterval) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (J.vmap M) := by
  have h := (contMDiff_slide I (M := M) J J).comp
    (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  simpa [Function.comp_def, slide_of_nonpos J J le_rfl] using h

theorem isLocalDiffeomorph_toFun (J : Subinterval) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ J.toFun := by
  intro t
  have hc : J.hi - J.lo ≠ 0 := sub_ne_zero.2 J.lt.ne'
  let d : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toFun := fun x => J.lo + (J.hi - J.lo) * x
      invFun := fun y => (y - J.lo) / (J.hi - J.lo)
      left_inv := fun x => by field_simp; ring
      right_inv := fun y => by field_simp; ring
      contMDiff_toFun := ((contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const _).contMDiff }
  have hcont : ContinuousAt J.toFun t := Continuous.continuousAt (by
    apply Continuous.subtype_mk
    fun_prop)
  refine (openUnitInterval.isLocalDiffeomorph_val (I := 𝓘(ℝ)) (J.toFun t)).of_comp hcont ?_
  exact (openUnitInterval.isLocalDiffeomorph_val (I := 𝓘(ℝ)) t).comp (P := ℝ) (K := 𝓘(ℝ))
    (d.isLocalDiffeomorph _)

variable (I) in
theorem isLocalDiffeomorph_vmap (J : Subinterval) :
    IsLocalDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (J.vmap M) := fun p =>
  ((Diffeomorph.refl I M ∞).isLocalDiffeomorph p.1).prodMap (isLocalDiffeomorph_toFun J p.2)

variable (I) in
theorem injective_mfderiv_vmap (J : Subinterval) (p : M × openUnitInterval) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap M) p) :=
  ((isLocalDiffeomorph_vmap I J).mfderivToContinuousLinearEquiv (by simp) p).injective

end Subinterval

end Skein

end Canon
