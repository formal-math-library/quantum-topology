/-
Tests for relative framed links of a marked surface.
-/
import Canon.Skein.RelativeFramedLink
import Canon.Lemmas.Skein.RelativeFramedLink.Arch
import Canon.Lemmas.Skein.RelativeFramedLink.Flip
import Canon.Lemmas.Skein.RelativeFramedLink.Ring
import Canon.Lemmas.Skein.RelativeFramedLink.Shear
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Skein.Wall.ParamDiffeo

/-!
# Tests for relative framed links of a marked surface

The marked surface of the examples is the closed half-plane `EuclideanHalfSpace 2`, the points
`(x, y)` of the plane with `x ≥ 0`, with its flat metric and with marked points on its boundary
line `x = 0`.  The examples are the band over the semicircle joining the marked points `(0, -1)`
and `(0, 1)`, at the heights between `-1/2` and `1/2`, and the cylinder over the circle of radius
`1` around the point `(3, 0)`, a closed component in the interior.

* General facts: the marked points are finitely many boundary points of the surface, and their
  number is even; a relative framed link is compact, lies strictly between the heights `-1` and
  `1`, contains the marked points at height `0`, and meets the boundary only over marked points;
  the empty set is a relative framed link exactly when there is no marked point; a framed link
  in the interior is a relative framed link of the surface without marked points; in every
  parametrisation the direction across a rectangle is upward at both of its ends.
* The role of the metric: it enters only through the directions perpendicular to the boundary at
  the marked points.  Two metrics with the same perpendiculars there, for instance a metric and
  a rescaling of it, have the same relative framed links, and without marked points every metric
  gives the same relative framed links.  A diffeomorphism of the surface whose differential
  carries the perpendiculars of one metric at the marked points to those of another metric
  carries the relative framed links of the first to relative framed links of the second.
* Examples: the semicircular band, which is the set of the points over the unit semicircle at
  the heights between `-1/2` and `1/2`; the cylinder over the circle, for every metric; the two
  together, a relative framed link with a closed component and a component with end points.
* Non-examples: the semicircular band which reaches the height `2`; the band lifted to the
  heights around `1/2`; the band with slanted ends; the band when a third point is marked, or
  when only one of its two end points is marked; the band over a sheared semicircle, which
  meets the boundary line at an angle of 45 degrees; the band around the semicircle with a half
  twist, which is framed upwards at one end and downwards at the other; the cylinder over the
  circle which reaches the height `2`; the cylinder over the circle when the two points are
  marked.
* Right angles are those of the metric: for a sheared metric of the half-plane the band over the
  sheared semicircle is a relative framed link and the semicircular band is not.  For a metric
  of the half-plane in which the direction `(1, τ)` is perpendicular to the boundary line at the
  two marked points, the band over the semicircle sheared by `σ` is a relative framed link
  exactly when `σ = τ`: the metric tilts the ends and nothing else.  The shear
  `(x, y) ↦ (x, y + x)` of the half-plane, which fixes the boundary line, matches the relative
  framed links of the flat metric with those of the sheared metric.
* The velocity of the centre line of an arch band; at the first end of the semicircular band it
  is `(π, 0)`, at constant height.
-/

namespace Skein

open scoped Manifold ContDiff
open Set HalfPlaneBand Arch

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {g : Bundle.RiemannianMetric fun x : S => TangentSpace I x} {P : Set S}
  {X : Set (S × ℝ)}

/-- A relative framed link lies strictly between the heights `-1` and `1`: it does not touch the
top and the bottom of the thickened surface. -/
theorem IsRelativeFramedLink.abs_lt_one (h : IsRelativeFramedLink I g P X) {q : S × ℝ}
    (hq : q ∈ X) : |q.2| < 1 := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  exact hpar.2.1 q hq

/-- A relative framed link is compact. -/
theorem IsRelativeFramedLink.isCompact (h : IsRelativeFramedLink I g P X) : IsCompact X := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  exact hpar.1.isCompact

/-- A relative framed link of `(S, P)` contains the marked points, at the height `0`. -/
theorem IsRelativeFramedLink.mk_zero_mem (h : IsRelativeFramedLink I g P X) {p : S}
    (hp : p ∈ P) : (p, (0 : ℝ)) ∈ X := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  have hmem : (p, (0 : ℝ)) ∈ (fun p => (p, (0 : ℝ))) '' P := ⟨p, hp, rfl⟩
  rw [← hpar.2.2.2.1] at hmem
  obtain ⟨j, t, ht, e⟩ := hmem
  rw [← e]
  refine arc_mem_bandSystemSet c a j ⟨?_, by simp⟩
  rcases ht with rfl | rfl <;> simp

/-- The marked points of a marked surface which has a relative framed link lie on the boundary
of the surface. -/
theorem IsRelativeFramedLink.subset_boundary (h : IsRelativeFramedLink I g P X) :
    P ⊆ I.boundary S := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  intro p hp
  have hmem : (p, (0 : ℝ)) ∈ (fun p => (p, (0 : ℝ))) '' P := ⟨p, hp, rfl⟩
  rw [← hpar.2.2.2.1] at hmem
  obtain ⟨j, t, ht, e⟩ := hmem
  have hb : a j (t, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    refine (hpar.1.2.2.2.2.1 j (t, 0) ⟨?_, by simp⟩).2 ht
    rcases ht with rfl | rfl <;> simp
  rw [e, ModelWithCorners.boundary_of_boundaryless_right] at hb
  exact hb.1

/-- A relative framed link of `(S, P)` meets the boundary of the thickened surface only over the
marked points. -/
theorem IsRelativeFramedLink.fst_mem_of_mem_boundary (h : IsRelativeFramedLink I g P X)
    {q : S × ℝ} (hq : q ∈ X) (hb : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : q.1 ∈ P := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  rcases hq with hq | hq
  · exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).1
      (bandSet_subset_interior hpar.1.1 hq))
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
    have ht : p.1 ∈ ({0, 1} : Set ℝ) := (hpar.1.2.2.2.2.1 j p hp).1 hb
    have hv := (hpar.2.2.1 j p.1 ht).1 p.2 hp.2
    have hmem : a j (p.1, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := by
      rw [← hpar.2.2.2.1]
      exact ⟨j, p.1, ht, rfl⟩
    obtain ⟨p', hp', e⟩ := hmem
    rw [show p = (p.1, p.2) from rfl, hv, ← e]
    exact hp'

/-- The marked points of a marked surface which has a relative framed link are finitely many. -/
theorem IsRelativeFramedLink.finite (h : IsRelativeFramedLink I g P X) : P.Finite := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  refine Finite.of_finite_image (f := fun p : S => (p, (0 : ℝ))) ?_
    (fun p _ p' _ e => (Prod.ext_iff.1 e).1)
  rw [← hpar.2.2.2.1]
  have hsub : {q | ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), a j (t, 0) = q} ⊆
      ⋃ j, (fun t : ℝ => a j (t, 0)) '' {0, 1} := by
    rintro q ⟨j, t, ht, rfl⟩
    exact mem_iUnion.2 ⟨j, t, ht, rfl⟩
  exact (finite_iUnion fun j => (toFinite ({0, 1} : Set ℝ)).image _).subset hsub

/-- A marked surface which has a relative framed link has an even number of marked points: each
component with end points has exactly two of them, and they are pairwise distinct. -/
theorem IsRelativeFramedLink.even_ncard (h : IsRelativeFramedLink I g P X) : Even P.ncard := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  let f : Fin m × Bool → S × ℝ := fun p => a p.1 (if p.2 then 1 else 0, 0)
  have hb : ∀ b : Bool, ((if b then (1 : ℝ) else 0, (0 : ℝ)) : ℝ × ℝ) ∈ bandRect := fun b =>
    ⟨by cases b <;> simp, by simp⟩
  have hf : Function.Injective f := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    obtain ⟨rfl, e'⟩ := hpar.1.2.2.2.1 j j' _ (hb b) _ (hb b') e
    have e'' : (if b then (1 : ℝ) else 0) = if b' then 1 else 0 := (Prod.ext_iff.1 e').1
    cases b <;> cases b' <;> simp_all
  have himg : range f = (fun p => (p, (0 : ℝ))) '' P := by
    rw [← hpar.2.2.2.1]
    ext q
    constructor
    · rintro ⟨⟨j, b⟩, rfl⟩
      exact ⟨j, _, by cases b <;> simp, rfl⟩
    · rintro ⟨j, t, rfl | rfl, rfl⟩
      · exact ⟨(j, false), by simp [f]⟩
      · exact ⟨(j, true), by simp [f]⟩
  have hcard : P.ncard = 2 * m := by
    rw [← ncard_image_of_injective P (f := fun p => (p, (0 : ℝ)))
      (fun p p' e => (Prod.ext_iff.1 e).1), ← himg, ← image_univ, ncard_image_of_injective _ hf,
      ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  exact ⟨m, by rw [hcard]; ring⟩

/-- The empty set is a relative framed link of `(S, P)` exactly when there is no marked
point. -/
theorem isRelativeFramedLink_empty_iff : IsRelativeFramedLink I g P ∅ ↔ P = ∅ := by
  constructor
  · intro h
    exact eq_empty_of_forall_notMem fun p hp => h.mk_zero_mem hp
  · rintro rfl
    refine ⟨0, 0, Fin.elim0, Fin.elim0,
      ⟨isBandSystem_elim0_right isBandFamily_elim0, ?_, fun j => j.elim0, ?_, fun j => j.elim0⟩,
      ((bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩).symm⟩
    · intro q hq
      rw [(bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩] at hq
      exact absurd hq (notMem_empty q)
    · rw [image_empty]
      exact eq_empty_of_forall_notMem fun q ⟨j, _⟩ => j.elim0

/-- A framed link in the interior of the thickened surface, lying strictly between the heights
`-1` and `1`, is a relative framed link of the surface without marked points. -/
theorem isRelativeFramedLink_of_isBandFamily {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) (hh : ∀ q ∈ bandSet c, |q.2| < 1) :
    IsRelativeFramedLink I g ∅ (bandSet c) := by
  refine ⟨n, 0, c, Fin.elim0,
    ⟨isBandSystem_elim0_right hc, ?_, fun j => j.elim0, ?_, fun j => j.elim0⟩,
    (bandSystemSet_elim0_right c).symm⟩
  · rw [bandSystemSet_elim0_right]
    exact hh
  · rw [image_empty]
    exact eq_empty_of_forall_notMem fun q ⟨j, _⟩ => j.elim0

/-- The metric enters only through the right angles that it defines with the boundary at the
marked points.  Two metrics for which the same tangent vectors are perpendicular to the boundary
of `S` at every marked point have the same relative framed links. -/
theorem isRelativeFramedLink_congr_metric
    {g' : Bundle.RiemannianMetric fun x : S => TangentSpace I x}
    (h : ∀ p ∈ P, ∀ v : TangentSpace I p,
      (∀ w ∈ Manifold.boundaryTangentSpace I p, g.inner p v w = 0) ↔
        ∀ w ∈ Manifold.boundaryTangentSpace I p, g'.inner p v w = 0) :
    IsRelativeFramedLink I g P X ↔ IsRelativeFramedLink I g' P X := by
  have key : ∀ g₁ g₂ : Bundle.RiemannianMetric fun x : S => TangentSpace I x,
      (∀ p ∈ P, ∀ v : TangentSpace I p,
        (∀ w ∈ Manifold.boundaryTangentSpace I p, g₁.inner p v w = 0) →
          ∀ w ∈ Manifold.boundaryTangentSpace I p, g₂.inner p v w = 0) →
      IsRelativeFramedLink I g₁ P X → IsRelativeFramedLink I g₂ P X := by
    rintro g₁ g₂ h12 ⟨n, m, c, a, hpar, rfl⟩
    refine ⟨n, m, c, a, ⟨hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, fun j t ht w hw μ => ?_⟩, rfl⟩
    have hmem : a j (t, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := by
      rw [← hpar.2.2.2.1]
      exact ⟨j, t, ht, rfl⟩
    have hP : (a j (t, 0)).1 ∈ P := by
      obtain ⟨p, hp, e⟩ := hmem
      rw [← e]
      exact hp
    have h0 : (centreVelocity I (a j) t).2 = 0 := by
      have := hpar.2.2.2.2 j t ht 0 (Submodule.zero_mem _) 1
      rwa [map_zero, zero_add, mul_one] at this
    have h1 : ∀ w ∈ Manifold.boundaryTangentSpace I (a j (t, 0)).1,
        g₁.inner (a j (t, 0)).1 (centreVelocity I (a j) t).1 w = 0 := by
      intro w hw
      have := hpar.2.2.2.2 j t ht w hw 0
      rwa [mul_zero, add_zero] at this
    rw [h12 _ hP _ h1 w hw, h0, zero_mul, add_zero]
  exact ⟨key g g' fun p hp v => (h p hp v).1, key g' g fun p hp v => (h p hp v).2⟩

/-- Without marked points the metric plays no role: a relative framed link of the surface
without marked points for one metric is one for every metric. -/
theorem isRelativeFramedLink_empty_marked_iff
    {g' : Bundle.RiemannianMetric fun x : S => TangentSpace I x} :
    IsRelativeFramedLink I g ∅ X ↔ IsRelativeFramedLink I g' ∅ X :=
  isRelativeFramedLink_congr_metric fun p hp => absurd hp (notMem_empty p)

/-- Rescaling the metric does not change the relative framed links: a metric which at every
marked point is a nonzero multiple of `g` has the same relative framed links as `g`. -/
theorem isRelativeFramedLink_congr_of_rescaled
    {g' : Bundle.RiemannianMetric fun x : S => TangentSpace I x}
    (h : ∀ p ∈ P, ∃ r : ℝ, r ≠ 0 ∧ ∀ v w : TangentSpace I p, g'.inner p v w = r * g.inner p v w) :
    IsRelativeFramedLink I g P X ↔ IsRelativeFramedLink I g' P X := by
  refine isRelativeFramedLink_congr_metric fun p hp v => ?_
  obtain ⟨r, hr, e⟩ := h p hp
  refine forall₂_congr fun w _ => ?_
  rw [e, mul_eq_zero, or_iff_right hr]

/-- Relative framed links are carried along by the diffeomorphisms of the surface that respect
right angles with the boundary at the marked points.  Let `φ` be a diffeomorphism of `S` whose
differential at every marked point `p` carries the vectors perpendicular to the boundary for the
metric `g` to vectors perpendicular to the boundary at `φ p` for the metric `g'`.  Then the map
`(z, h) ↦ (φ z, h)` carries every relative framed link of `(S, P)` for `g` to a relative framed
link of `(S, φ(P))` for `g'`. -/
theorem IsRelativeFramedLink.image_diffeomorph
    {g' : Bundle.RiemannianMetric fun x : S => TangentSpace I x} (φ : S ≃ₘ⟮I, I⟯ S)
    (hφ : ∀ p ∈ P, ∀ v : TangentSpace I p,
      (∀ w ∈ Manifold.boundaryTangentSpace I p, g.inner p v w = 0) →
        ∀ w ∈ Manifold.boundaryTangentSpace I (φ p), g'.inner (φ p) (mfderiv I I φ p v) w = 0)
    (h : IsRelativeFramedLink I g P X) :
    IsRelativeFramedLink I g' (φ '' P) (Prod.map φ id '' X) := by
  obtain ⟨n, m, c, a, hpar, rfl⟩ := h
  let Θ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hset : bandSystemSet (fun i q => Θ (c i q)) (fun j q => Θ (a j q)) =
      Prod.map φ id '' bandSystemSet c a := TangleStack.bandSystemSet_comp Θ c a
  refine ⟨n, m, fun i q => Θ (c i q), fun j q => Θ (a j q),
    ⟨hpar.1.comp_diffeomorph Θ, ?_, fun j t ht => ⟨fun s hs => ?_, (hpar.2.2.1 j t ht).2⟩, ?_,
      fun j t ht w hw μ => ?_⟩, hset.symm⟩
  · rw [hset]
    rintro _ ⟨q, hq, rfl⟩
    exact hpar.2.1 q hq
  · exact congrArg φ ((hpar.2.2.1 j t ht).1 s hs)
  · ext q
    constructor
    · rintro ⟨j, t, ht, rfl⟩
      have hmem : a j (t, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := by
        rw [← hpar.2.2.2.1]
        exact ⟨j, t, ht, rfl⟩
      obtain ⟨p, hp, e⟩ := hmem
      exact ⟨φ p, ⟨p, hp, rfl⟩, congrArg Θ e⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hmem : (p, (0 : ℝ)) ∈ {q | ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), a j (t, 0) = q} := by
        rw [hpar.2.2.2.1]
        exact ⟨p, hp, rfl⟩
      obtain ⟨j, t, ht, e⟩ := hmem
      exact ⟨j, t, ht, congrArg Θ e⟩
  · have hmem : a j (t, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := by
      rw [← hpar.2.2.2.1]
      exact ⟨j, t, ht, rfl⟩
    have hP : (a j (t, 0)).1 ∈ P := by
      obtain ⟨p, hp, e⟩ := hmem
      rw [← e]
      exact hp
    have h0 : (centreVelocity I (a j) t).2 = 0 := by
      have := hpar.2.2.2.2 j t ht 0 (Submodule.zero_mem _) 1
      rwa [map_zero, zero_add, mul_one] at this
    have h1 : ∀ w ∈ Manifold.boundaryTangentSpace I (a j (t, 0)).1,
        g.inner (a j (t, 0)).1 (centreVelocity I (a j) t).1 w = 0 := by
      intro w hw
      have := hpar.2.2.2.2 j t ht w hw 0
      rwa [mul_zero, add_zero] at this
    have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := by
      refine ⟨?_, by simp⟩
      rcases ht with rfl | rfl <;> simp
    have h7 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => Θ (a j q)) bandRect (t, 0) =
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Θ (a j (t, 0))).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, 0)) :=
      mfderiv_comp_mfderivWithin _ (Θ.contMDiff.mdifferentiable (by simp) _)
        ((hpar.1.2.1 j).mdifferentiableOn (by simp) _ hp)
        (TangleStack.uniqueMDiffOn_bandRect _ hp)
    have h8 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Θ (a j (t, 0)) =
        (mfderiv I I φ (a j (t, 0)).1).prodMap
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (a j (t, 0)).2) :=
      mfderiv_prodMap (φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
    have hvel : centreVelocity I (fun q => Θ (a j q)) t =
        (mfderiv I I φ (a j (t, 0)).1 (centreVelocity I (a j) t).1,
          (centreVelocity I (a j) t).2) := by
      show mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => Θ (a j q)) bandRect (t, 0)
        ((1, 0) : ℝ × ℝ) = _
      rw [h7, h8, mfderiv_id]
      rfl
    rw [hvel]
    show g'.inner (φ (a j (t, 0)).1) (mfderiv I I φ (a j (t, 0)).1 (centreVelocity I (a j) t).1) w +
      (centreVelocity I (a j) t).2 * μ = 0
    rw [hφ _ hP _ h1 w hw, h0, zero_mul, add_zero]

/-- The framing at the end points is upward, not merely vertical.  Every parametrisation presents
a relative framed link, and the variable `s` across a band increases upwards at both ends of
each rectangle: there the corner `s = 1` lies above the height `0` of the marked point and the
corner `s = -1` below it. -/
theorem IsRelativeFramedLinkParam.corner_heights {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsRelativeFramedLinkParam I g P c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    IsRelativeFramedLink I g P (bandSystemSet c a) ∧
      (a j (t, -1)).2 < 0 ∧ 0 < (a j (t, 1)).2 := by
  have h0 : (a j (t, 0)).2 = 0 := by
    have hmem : a j (t, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := by
      rw [← h.2.2.2.1]
      exact ⟨j, t, ht, rfl⟩
    obtain ⟨p, -, e⟩ := hmem
    rw [← e]
  have hmono := (h.2.2.1 j t ht).2
  refine ⟨⟨n, m, c, a, h, rfl⟩, ?_, ?_⟩
  · have := hmono (a := -1) (b := 0) (by simp) (by simp) (by norm_num)
    simpa [h0] using this
  · have := hmono (a := 0) (b := 1) (by simp) (by simp) (by norm_num)
    simpa [h0] using this

end General

section HalfPlane

/-- The band of half-width `1/2` over the semicircle from `(0, -1)` to `(0, 1)`, at the heights
between `-1/2` and `1/2`, is a relative framed link of the closed half-plane with the two marked
points `(0, -1)` and `(0, 1)`, for the flat metric. -/
theorem isRelativeFramedLink_archBand :
    IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 0 (1 / 2) '' bandRect) := by
  refine ⟨0, 1, Fin.elim0, fun _ => archBand 0 0 0 (1 / 2),
    ⟨isBandSystem_archBand (by norm_num), fun q hq => ?_,
      fun _ t ht => ⟨fun s _ => archBand_end_fst ht s, archBand_snd_strictMonoOn (by norm_num) t⟩,
      ?_, fun _ t ht w hw μ => archBand_perp ht hw μ⟩, (bandSystemSet_single _).symm⟩
  · rw [bandSystemSet_single] at hq
    exact abs_snd_lt_of_mem_archBand (by norm_num) hq
  · rw [archBand_ends, image_pair]

/-- The semicircular band of half-width `2` reaches the height `2`, above the top of the
thickened half-plane: it is not a relative framed link. -/
theorem not_isRelativeFramedLink_archBand_tall :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 0 2 '' bandRect) := by
  intro h
  have hlt := h.abs_lt_one (q := archBand 0 0 0 2 (0, 1))
    ⟨(0, 1), mk_one_mem_bandRect (by simp), rfl⟩
  rw [archBand_snd] at hlt
  norm_num at hlt

/-- The semicircular band lifted to the heights between `1/4` and `3/4` is not a relative framed
link: the marked points are at the height `0`, and the band does not pass through them. -/
theorem not_isRelativeFramedLink_archBand_shifted :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 (1 / 2) (1 / 4) '' bandRect) := by
  intro h
  have hq := h.mk_zero_mem (p := pt 0 (-1)) (by simp)
  have hle := abs_snd_sub_le_of_mem_archBand hq
  norm_num [abs_of_pos] at hle

/-- The semicircular band with slanted ends is not a relative framed link: its end over the
point `(0, -1)` also passes over the point `(0, -3/4)`, so the framing is not vertical there. -/
theorem not_isRelativeFramedLink_archBand_slanted :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 (1 / 4) 0 (1 / 2) '' bandRect) := by
  intro h
  have hp : ((0, 1) : ℝ × ℝ) ∈ bandRect := mk_one_mem_bandRect (by simp)
  have hmem := h.fst_mem_of_mem_boundary ⟨(0, 1), hp, rfl⟩
    ((archBand_mem_boundary_iff hp).2 (Or.inl rfl))
  rw [archBand_zero] at hmem
  rcases hmem with e | e
  · have := pt_zero_eq_iff.1 e
    norm_num at this
  · have := pt_zero_eq_iff.1 e
    norm_num at this

/-- The semicircular band is not a relative framed link when the point `(0, 0)` is marked as
well: no component ends there. -/
theorem not_isRelativeFramedLink_archBand_of_extra_mark :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric
      ({pt 0 (-1), pt 0 0, pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 0 (1 / 2) '' bandRect) := by
  intro h
  have hq := h.mk_zero_mem (p := pt 0 0) (by simp)
  have hb : (pt 0 0, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨isBoundaryPoint_pt_zero 0, mem_univ _⟩
  obtain ⟨s, -, e | e⟩ := exists_of_mem_archBand_of_mem_boundary hq hb
  · have := pt_zero_eq_iff.1 (Prod.ext_iff.1 e).1
    norm_num at this
  · have := pt_zero_eq_iff.1 (Prod.ext_iff.1 e).1
    norm_num at this

/-- The semicircular band is not a relative framed link when only the point `(0, -1)` is marked:
its other end point is not a marked point. -/
theorem not_isRelativeFramedLink_archBand_of_missing_mark :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1)} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 0 (1 / 2) '' bandRect) := by
  intro h
  have hp : ((1, 0) : ℝ × ℝ) ∈ bandRect := ⟨by simp, by simp⟩
  have hmem := h.fst_mem_of_mem_boundary ⟨(1, 0), hp, rfl⟩
    ((archBand_mem_boundary_iff hp).2 (Or.inr rfl))
  rw [archBand_one] at hmem
  have := pt_zero_eq_iff.1 (mem_singleton_iff.1 hmem)
  norm_num at this

/-- The band over the sheared semicircle `(sin (π t), -cos (π t) + sin (π t))`, which joins the
two marked points and has vertical ends at the height `0`, is not a relative framed link for the
flat metric: its centre line meets the boundary line at an angle of 45 degrees.  No other
parametrisation of its set of points helps. -/
theorem not_isRelativeFramedLink_archBand_sheared :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 1 0 0 (1 / 2) '' bandRect) := by
  rintro ⟨n, m, c, a, hpar, hX⟩
  have hmem : (pt 0 (-1), (0 : ℝ)) ∈
      (fun p => (p, (0 : ℝ))) '' ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)) :=
    ⟨_, by simp, rfl⟩
  rw [← hpar.2.2.2.1] at hmem
  obtain ⟨j, t, ht, e⟩ := hmem
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  refine false_of_perp_of_subset_archBand (h₀ := 0) (r := 1 / 2) one_ne_zero hpar.1 j ht'
    (fun s hs => ?_) ?_ (hpar.2.2.2.2 j t ht)
  · rw [hX]
    exact arc_mem_bandSystemSet c a j ⟨hs, by simp⟩
  · rw [e]
    exact isBoundaryPoint_pt_zero (-1)

/-- Something that fails: a band with a half twist.  The flipped band is a band around the
semicircle from `(0, -1)` to `(0, 1)` whose two ends are vertical segments around the marked
points at the height `0` and whose centre line, the semicircle, meets the boundary line at a
right angle.  But the direction across the band turns by half a turn along the way: the band is
framed upwards at its first end and downwards at its second end.  It is not a relative framed
link: no parametrisation of its set of points runs through both ends upwards. -/
theorem not_isRelativeFramedLink_flipBand :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (flipBand '' bandRect) := by
  rintro ⟨n, m, c, a, hpar, hX⟩
  have hmem : (pt 0 (-1), (0 : ℝ)) ∈
      (fun p => (p, (0 : ℝ))) '' ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)) :=
    ⟨_, by simp, rfl⟩
  rw [← hpar.2.2.2.1] at hmem
  obtain ⟨j, -, -, -⟩ := hmem
  refine false_of_upward_of_subset_flipBand hpar.1 j (fun p hp => ?_) (fun t ht => ?_)
    (fun t ht => (hpar.2.2.1 j t ht).2)
  · rw [hX]
    exact arc_mem_bandSystemSet c a j hp
  · have hmem' : a j (t, 0) ∈
        (fun p => (p, (0 : ℝ))) '' ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)) := by
      rw [← hpar.2.2.2.1]
      exact ⟨j, t, ht, rfl⟩
    obtain ⟨p, -, e⟩ := hmem'
    rw [← e]

/-- Right angles are those of the metric of the surface.  For the sheared metric
`⟨v, w⟩ = v₀ w₀ + (v₁ - v₀) (w₁ - w₀)` of the half-plane, in which the lines of slope `1` are
perpendicular to the boundary line, the band over the sheared semicircle is a relative framed
link. -/
theorem isRelativeFramedLink_archBand_sheared_shearMetric :
    IsRelativeFramedLink (𝓡∂ 2) shearMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 1 0 0 (1 / 2) '' bandRect) := by
  refine ⟨0, 1, Fin.elim0, fun _ => archBand 1 0 0 (1 / 2),
    ⟨isBandSystem_archBand (by norm_num), fun q hq => ?_,
      fun _ t ht => ⟨fun s _ => archBand_end_fst ht s, archBand_snd_strictMonoOn (by norm_num) t⟩,
      ?_, fun _ t ht w hw μ => archBand_perp_shear ht hw μ⟩, (bandSystemSet_single _).symm⟩
  · rw [bandSystemSet_single] at hq
    exact abs_snd_lt_of_mem_archBand (by norm_num) hq
  · rw [archBand_ends, image_pair]

/-- For the sheared metric of the half-plane the semicircular band, a relative framed link for
the flat metric, is not a relative framed link: its centre line does not meet the boundary line
at a right angle of the sheared metric. -/
theorem not_isRelativeFramedLink_archBand_shearMetric :
    ¬ IsRelativeFramedLink (𝓡∂ 2) shearMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      (archBand 0 0 0 (1 / 2) '' bandRect) := by
  rintro ⟨n, m, c, a, hpar, hX⟩
  have hmem : (pt 0 (-1), (0 : ℝ)) ∈
      (fun p => (p, (0 : ℝ))) '' ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)) :=
    ⟨_, by simp, rfl⟩
  rw [← hpar.2.2.2.1] at hmem
  obtain ⟨j, t, ht, e⟩ := hmem
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  refine false_of_perp_shear_of_subset_archBand (h₀ := 0) (r := 1 / 2) hpar.1 j ht'
    (fun s hs => ?_) ?_ (hpar.2.2.2.2 j t ht)
  · rw [hX]
    exact arc_mem_bandSystemSet c a j ⟨hs, by simp⟩
  · rw [e]
    exact isBoundaryPoint_pt_zero (-1)

/-- A closed component.  The cylinder over the circle of radius `1` around the point `(3, 0)`,
at the heights between `-1/2` and `1/2`, is a relative framed link of the half-plane without
marked points, for every metric: an embedded annulus in the interior. -/
theorem isRelativeFramedLink_ring
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x) :
    IsRelativeFramedLink (𝓡∂ 2) g ∅
      {q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
  rw [← bandSet_ringBand (by norm_num)]
  refine isRelativeFramedLink_of_isBandFamily (isBandFamily_ringBand (by norm_num)) fun q hq => ?_
  rw [bandSet_ringBand (by norm_num)] at hq
  exact lt_of_le_of_lt hq.2 (by norm_num)

/-- A relative framed link with a closed component and a component with end points: the cylinder
over the circle of radius `1` around the point `(3, 0)` together with the band over the unit
semicircle, in the half-plane with the two marked points `(0, -1)` and `(0, 1)`. -/
theorem isRelativeFramedLink_ring_union_semicircle :
    IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      ({q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} ∪
        {q : EuclideanHalfSpace 2 × ℝ | q.1.val 0 ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2}) := by
  have hset : archBand 0 0 0 (1 / 2) '' bandRect = {q : EuclideanHalfSpace 2 × ℝ |
      q.1.val 0 ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
    rw [image_archBand (by norm_num)]
    simp only [zero_mul, sub_zero]
  refine ⟨1, 1, fun _ => ringBand (1 / 2), fun _ => archBand 0 0 0 (1 / 2),
    ⟨isBandSystem_ringBand_archBand (by norm_num) (by norm_num), fun q hq => ?_,
      fun _ t ht => ⟨fun s _ => archBand_end_fst ht s, archBand_snd_strictMonoOn (by norm_num) t⟩,
      ?_, fun _ t ht w hw μ => archBand_perp ht hw μ⟩, ?_⟩
  · rcases hq with hq | hq
    · rw [bandSet_ringBand (by norm_num)] at hq
      exact lt_of_le_of_lt hq.2 (by norm_num)
    · rw [arcBandSet_single] at hq
      exact abs_snd_lt_of_mem_archBand (by norm_num) hq
  · rw [archBand_ends, image_pair]
  · rw [bandSystemSet, bandSet_ringBand (by norm_num), arcBandSet_single, hset]

/-- The cylinder over the same circle at the heights between `-2` and `2` leaves the thickened
half-plane: it is not a relative framed link, for any metric. -/
theorem not_isRelativeFramedLink_ring_tall
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x) :
    ¬ IsRelativeFramedLink (𝓡∂ 2) g ∅
      {q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 2} := by
  intro h
  have hmem : (pt 4 0, (2 : ℝ)) ∈
      {q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 2} := by
    refine ⟨?_, by norm_num⟩
    show ((pt 4 0).val 0 - 3) ^ 2 + (pt 4 0).val 1 ^ 2 = 1
    rw [pt_val_zero, pt_val_one]
    norm_num
  have hlt := h.abs_lt_one hmem
  norm_num at hlt

/-- The cylinder over the circle alone is not a relative framed link when the points `(0, -1)`
and `(0, 1)` are marked: a closed component has no end points, and the marked points are not on
it. -/
theorem not_isRelativeFramedLink_ring_of_marks :
    ¬ IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      {q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
  intro h
  have hq := h.mk_zero_mem (p := pt 0 (-1)) (by simp)
  have h1 : ((pt 0 (-1)).val 0 - 3) ^ 2 + (pt 0 (-1)).val 1 ^ 2 = 1 := hq.1
  rw [pt_val_zero, pt_val_one] at h1
  norm_num at h1

/-- The metric tilts the ends and nothing else.  Let `g` be a metric of the half-plane in which
the direction `(1, τ)` is perpendicular to the boundary line at the two marked points.  Then the
band over the sheared semicircle `x ^ 2 + (y - σ x) ^ 2 = 1`, at the heights between `-1/2` and
`1/2`, is a relative framed link exactly when `σ = τ`. -/
theorem isRelativeFramedLink_shearedSemicircle_iff
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x) (σ τ : ℝ)
    (hg : ∀ p ∈ ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)),
      g.inner p (!₂[1, τ] : EuclideanSpace ℝ (Fin 2)) (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0) :
    IsRelativeFramedLink (𝓡∂ 2) g ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
        {q : EuclideanHalfSpace 2 × ℝ |
          q.1.val 0 ^ 2 + (q.1.val 1 - σ * q.1.val 0) ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} ↔ σ = τ := by
  rw [← image_archBand (by norm_num)]
  constructor
  · rintro ⟨n, m, c, a, hpar, hX⟩
    by_contra hne
    have hmem : (pt 0 (-1), (0 : ℝ)) ∈
        (fun p => (p, (0 : ℝ))) '' ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2)) :=
      ⟨_, by simp, rfl⟩
    rw [← hpar.2.2.2.1] at hmem
    obtain ⟨j, t, ht, e⟩ := hmem
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine false_of_perp_of_slope_of_subset_archBand (σ := σ) (h₀ := 0) (r := 1 / 2) g hpar.1 j
      ht' (fun s hs => ?_) ?_ ?_ (hpar.2.2.2.2 j t ht)
    · rw [hX]
      exact arc_mem_bandSystemSet c a j ⟨hs, by simp⟩
    · rw [e]
      exact isBoundaryPoint_pt_zero (-1)
    · rw [e]
      exact inner_slope_ne_zero g (hg _ (by simp)) hne
  · rintro rfl
    refine ⟨0, 1, Fin.elim0, fun _ => archBand σ 0 0 (1 / 2),
      ⟨isBandSystem_archBand (by norm_num), fun q hq => ?_,
        fun _ t ht => ⟨fun s _ => archBand_end_fst ht s, archBand_snd_strictMonoOn (by norm_num) t⟩,
        ?_, fun _ t ht w hw μ => archBand_perp_of_slope g ht (hg _ ?_) hw μ⟩,
      (bandSystemSet_single _).symm⟩
    · rw [bandSystemSet_single] at hq
      exact abs_snd_lt_of_mem_archBand (by norm_num) hq
    · rw [archBand_ends, image_pair]
    · rcases ht with rfl | rfl
      · rw [archBand_zero]
        simp
      · rw [archBand_one]
        simp

/-- The main example, in coordinates.  The marked points are the points `(0, -1)` and `(0, 1)`
of the boundary line, the flat metric is the standard inner product of the plane, and for it the
band over the unit semicircle `x ^ 2 + y ^ 2 = 1`, at the heights between `-1/2` and `1/2`, is a
relative framed link. -/
theorem isRelativeFramedLink_semicircle :
    (pt 0 (-1)).val = !₂[0, -1] ∧ (pt 0 1).val = !₂[0, 1] ∧
      (∀ (x : EuclideanHalfSpace 2) (v w : EuclideanSpace ℝ (Fin 2)),
        flatMetric.inner x v w = v 0 * w 0 + v 1 * w 1) ∧
      IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
        {q : EuclideanHalfSpace 2 × ℝ | q.1.val 0 ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
  refine ⟨by rw [pt_val, max_self], by rw [pt_val, max_self], flatMetric_inner, ?_⟩
  have h := (isRelativeFramedLink_shearedSemicircle_iff flatMetric 0 0 fun p _ => by
    rw [flatMetric_inner]
    simp).2 rfl
  simpa only [zero_mul, sub_zero] using h

/-- The same for the sheared metric, in coordinates: it is the inner product
`⟨v, w⟩ = v₀ w₀ + (v₁ - v₀) (w₁ - w₀)`, and for it the band over the sheared semicircle
`x ^ 2 + (y - x) ^ 2 = 1`, at the heights between `-1/2` and `1/2`, is a relative framed link. -/
theorem isRelativeFramedLink_shearedSemicircle_shearMetric :
    (∀ (x : EuclideanHalfSpace 2) (v w : EuclideanSpace ℝ (Fin 2)),
        shearMetric.inner x v w = v 0 * w 0 + (v 1 - v 0) * (w 1 - w 0)) ∧
      IsRelativeFramedLink (𝓡∂ 2) shearMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
        {q : EuclideanHalfSpace 2 × ℝ |
          q.1.val 0 ^ 2 + (q.1.val 1 - q.1.val 0) ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
  refine ⟨shearMetric_inner, ?_⟩
  have h := (isRelativeFramedLink_shearedSemicircle_iff shearMetric 1 1 fun p _ => by
    rw [shearMetric_inner]
    simp).2 rfl
  simpa only [one_mul] using h

/-- For the sheared metric the band over the unit semicircle `x ^ 2 + y ^ 2 = 1`, a relative
framed link for the flat metric, is not a relative framed link. -/
theorem not_isRelativeFramedLink_semicircle_shearMetric :
    ¬ IsRelativeFramedLink (𝓡∂ 2) shearMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      {q : EuclideanHalfSpace 2 × ℝ | q.1.val 0 ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
  intro h
  have h' : IsRelativeFramedLink (𝓡∂ 2) shearMetric
      ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
      {q : EuclideanHalfSpace 2 × ℝ |
        q.1.val 0 ^ 2 + (q.1.val 1 - 0 * q.1.val 0) ^ 2 = 1 ∧ |q.2| ≤ 1 / 2} := by
    simpa only [zero_mul, sub_zero] using h
  refine zero_ne_one
    ((isRelativeFramedLink_shearedSemicircle_iff shearMetric 0 1 fun p _ => ?_).1 h')
  rw [shearMetric_inner]
  simp

/-- The flat metric and the sheared metric of the half-plane have the same relative framed links
up to the shear `(x, y) ↦ (x, y + x)` of the half-plane, which fixes the boundary line: a set is
a relative framed link for the flat metric exactly when its image under the shear is a relative
framed link for the sheared metric. -/
theorem isRelativeFramedLink_shearMetric_image_iff {P : Set (EuclideanHalfSpace 2)}
    {X : Set (EuclideanHalfSpace 2 × ℝ)} :
    IsRelativeFramedLink (𝓡∂ 2) shearMetric P
        ((fun q : EuclideanHalfSpace 2 × ℝ => (pt (q.1.val 0) (q.1.val 1 + q.1.val 0), q.2)) '' X) ↔
      IsRelativeFramedLink (𝓡∂ 2) flatMetric P X := by
  have hmap : (fun q : EuclideanHalfSpace 2 × ℝ =>
      (pt (q.1.val 0) (q.1.val 1 + q.1.val 0), q.2)) = Prod.map (shearDiffeo 1) id := by
    funext q
    rw [map_shearDiffeo_id, one_mul]
  have hfix : ∀ (σ : ℝ) {Q : Set (EuclideanHalfSpace 2)},
      Q ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → shearDiffeo σ '' Q = Q := by
    intro σ Q hQ
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [shearDiffeo_apply_of_mem_boundary σ (hQ hp)]
    · intro hx
      exact ⟨x, hx, shearDiffeo_apply_of_mem_boundary σ (hQ hx)⟩
  have hid : (fun q : EuclideanHalfSpace 2 × ℝ =>
      Prod.map (shearDiffeo (-1)) id (Prod.map (shearDiffeo 1) id q)) = id :=
    funext fun q => Prod.ext (shearDiffeo_neg_apply_shearDiffeo 1 q.1) rfl
  rw [hmap]
  constructor
  · intro h
    have hperp : ∀ p ∈ P, ∀ v : TangentSpace (𝓡∂ 2) p,
        (∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) p, shearMetric.inner p v w = 0) →
          ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (shearDiffeo (-1) p),
            flatMetric.inner (shearDiffeo (-1) p)
              (mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo (-1)) p v) w = 0 := by
      intro p hp v hv w hw
      have hb := h.subset_boundary hp
      rw [shearDiffeo_apply_of_mem_boundary (-1) hb] at hw ⊢
      exact flatMetric_inner_mfderiv_shearDiffeo hb hv hw
    have h' := h.image_diffeomorph (shearDiffeo (-1)) hperp
    rwa [hfix (-1) h.subset_boundary, image_image, hid, image_id] at h'
  · intro h
    have hperp : ∀ p ∈ P, ∀ v : TangentSpace (𝓡∂ 2) p,
        (∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) p, flatMetric.inner p v w = 0) →
          ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (shearDiffeo 1 p),
            shearMetric.inner (shearDiffeo 1 p)
              (mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo 1) p v) w = 0 := by
      intro p hp v hv w hw
      have hb := h.subset_boundary hp
      rw [shearDiffeo_apply_of_mem_boundary 1 hb] at hw ⊢
      exact shearMetric_inner_mfderiv_shearDiffeo hb hv hw
    have h' := h.image_diffeomorph (shearDiffeo 1) hperp
    rwa [hfix 1 h.subset_boundary] at h'

/-- The velocity of the centre line of an arch band at the time `t`: the horizontal part is
`(π cos (π t), π sin (π t) + σ π cos (π t))`, the derivative of the curve
`(sin (π t), -cos (π t) + σ sin (π t))` under the centre line, and the height does not change. -/
theorem centreVelocity_archBand (σ lam h₀ r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    centreVelocity (𝓡∂ 2) (archBand σ lam h₀ r) t =
      ((!₂[Real.pi * Real.cos (Real.pi * t),
          Real.pi * Real.sin (Real.pi * t) + σ * (Real.pi * Real.cos (Real.pi * t))] :
        EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :=
  archBand_velocity ht

/-- The centre line of the semicircular band leaves its first end point with the velocity
`(π, 0)`, along the inward normal of the boundary line, at constant height. -/
theorem centreVelocity_archBand_zero :
    centreVelocity (𝓡∂ 2) (archBand 0 0 0 (1 / 2)) 0 =
      ((!₂[Real.pi, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  rw [centreVelocity_archBand 0 0 0 (1 / 2) (by simp)]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_mul, add_zero]
  rfl

/-- The semicircular band is a relative framed link whose centre line leaves the first marked
point `(0, -1)` with the velocity `(π, 0)` at constant height: the velocity is taken along the
band, not across it, and points along the inward normal of the boundary line. -/
theorem isRelativeFramedLink_archBand_and_centreVelocity :
    IsRelativeFramedLink (𝓡∂ 2) flatMetric ({pt 0 (-1), pt 0 1} : Set (EuclideanHalfSpace 2))
        (archBand 0 0 0 (1 / 2) '' bandRect) ∧
      centreVelocity (𝓡∂ 2) (archBand 0 0 0 (1 / 2)) 0 =
        ((!₂[Real.pi, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :=
  ⟨isRelativeFramedLink_archBand, centreVelocity_archBand_zero⟩

end HalfPlane

end Skein
