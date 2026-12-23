/-
Tests for flat discs and their framed boundaries.
-/
import Canon.TopManifold.FlatDisc
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.DiscEmbedding.Framing.Unique
import Canon.Lemmas.TopManifold.FlatDiscModel
import Canon.Lemmas.TopManifold.FlatDiscFraming
import Canon.Lemmas.TopManifold.FlatDiscSlice
import Canon.Lemmas.TopManifold.FlatDiscVariants
import Canon.Lemmas.TopManifold.SphereTubeTwist
import Canon.Lemmas.Manifold.HalfSpaceDiscThickening

/-!
# Tests for flat discs and framed boundaries

* The paraboloid in the half-space `ℝ⁴₊`, thickened, is a flat disc with the framed boundary of
  the immersed paraboloid, and so it is with any linear coordinates on its normal plane, those
  reversing the plane included.
* Inducing one framing is symmetric and transitive, and in `S¹ × ℝ²` the product tube and the
  tube turned once induce different framings.
* A framing twisted once along the circle is not the same: its pushoff links the circle.
* A disc with that framing over the circle has not the framed boundary of the paraboloid.
* In `S¹ × S²` two tubes about `S¹ × N` whose pushoffs are homotopic off the curve, though not
  near it, induce different framings.
* A flat disc that differs inside from the paraboloid has its framed boundary, and no flat disc
  has the framed boundary of a discontinuous disc.
* The same disc run backwards along the circle has another boundary curve.
* A disc squashed along one normal direction is no flat disc, nor is one in the interior.
* The core of a flat disc is a slice disc bounded by the image of the circle.
-/

noncomputable section

namespace TopManifold.FlatDiscSanity

open Set Metric Filter FlatDiscModel Manifold.HalfSpace Manifold.HalfSpace.DiscModel
open scoped Manifold Topology

/-- The boundary of the half-space. -/
abbrev Wall : Set (EuclideanHalfSpace 4) := (𝓡∂ 4).boundary (EuclideanHalfSpace 4)

/-- The standard disc is a flat disc. -/
theorem isFlatDiscEmbedding_flatDisc : IsFlatDiscEmbedding flatDisc :=
  ⟨isOpenEmbedding_flatDisc, flatDisc_mem_boundary_iff⟩

/-- Linear coordinates on the normal plane may be changed. -/
theorem isFlatDiscEmbedding_comp_linear (A : Plane ≃L[ℝ] Plane) :
    IsFlatDiscEmbedding fun p : Disc × Plane => flatDisc (p.1, A p.2) :=
  ⟨isOpenEmbedding_flatDisc.comp
      ((Homeomorph.refl Disc).prodCongr A.toHomeomorph).isOpenEmbedding,
    fun p => flatDisc_mem_boundary_iff (p.1, A p.2)⟩

/-- Squashed along one normal direction the disc is no flat disc, although continuous and with
exactly the circle's points on the boundary. -/
theorem not_isFlatDiscEmbedding_squashed :
    ¬ IsFlatDiscEmbedding fun p : Disc × Plane => flatDisc (p.1, !₂[p.2 0, 0]) := fun h => by
  have h1 := congrArg (fun q : Disc × Plane => q.2 1) (h.isOpenEmbedding.injective
    (a₁ := (⟨0, mem_closedBall_self zero_le_one⟩, !₂[0, 1]))
    (a₂ := (⟨0, mem_closedBall_self zero_le_one⟩, 0)) rfl)
  simp at h1

/-- The core of a flat disc is an embedded disc. -/
theorem isEmbedding_core {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] {e : Disc × Plane → M} (h : IsFlatDiscEmbedding e) :
    Topology.IsEmbedding fun x => e (x, 0) :=
  h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The core of a flat disc is a slice disc. -/
theorem isSliceDisc_core {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 4) M] {e : Disc × Plane → M} (h : IsFlatDiscEmbedding e) :
    IsSliceDisc (range fun x => e (x, 0)) ((fun x => e (x, 0)) '' {x | ‖(x : Plane)‖ = 1}) :=
  h.isSliceDisc

/-- The standard disc, pushed one unit along the axis transverse to the wall. -/
def lifted (p : Disc × Plane) : EuclideanHalfSpace 4 :=
  ⟨(flatDisc p).1 + EuclideanSpace.single 0 1, by
    simpa using add_nonneg (flatDisc p).2 zero_le_one⟩

/-- The standard disc pushed into the interior is no flat disc. -/
theorem not_isFlatDiscEmbedding_lifted : ¬ IsFlatDiscEmbedding lifted := fun h => by
  let s : Disc := edge ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := Manifold.HalfSpace.mem_boundary_iff.1
    ((h.mem_boundary_iff (s, 0)).2 (by simp [s, edge]))
  simp [lifted, flatDisc, s, edge] at h1

/-- Inducing one framing is symmetric. -/
theorem induceSameFramingIn_symm {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {B : Set Y} {φ ψ : S → Plane → Y} (h : InduceSameFramingIn B φ ψ) :
    InduceSameFramingIn B ψ φ :=
  h.symm

/-- Inducing one framing is transitive. -/
theorem induceSameFramingIn_trans {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {B : Set Y} {φ ψ χ : S → Plane → Y} (h : InduceSameFramingIn B φ ψ)
    (h' : InduceSameFramingIn B ψ χ) : InduceSameFramingIn B φ χ :=
  h.trans h'

/-- The boundary circle of the paraboloid is embedded. -/
theorem injOn_disc_sphere : InjOn disc (sphere (0 : Plane) 1) := fun x hx y hy h => by
  have h' := (thick_eq_flatDisc (edge ⟨x, hx⟩) 0).symm.trans
    (h.trans (thick_eq_flatDisc (edge ⟨y, hy⟩) 0))
  exact congrArg (fun q : Disc × Plane => (q.1 : Plane)) (isOpenEmbedding_flatDisc.injective h')

/-- The standard pushoff and one in other linear coordinates give one framing. -/
theorem induceSameFramingIn_linear (A : Plane ≃L[ℝ] Plane) :
    InduceSameFramingIn Wall (fun (s : UnitCircle) v => flatDisc (edge s, v))
      (fun s v => flatDisc (edge s, A v)) := by
  have : T2Space (EuclideanHalfSpace 4) := Topology.IsEmbedding.subtypeVal.t2Space
  have h := DiscEmbedding.induceSameFramingIn_of_isNormalThickening injOn_disc_sphere
    Manifold.HalfSpace.DiscModel.isNormalThickening_thick
    (Manifold.HalfSpace.DiscModel.isNormalThickening_thick_linear A)
  have e : ∀ L : Plane → Plane, (fun (s : UnitCircle) (v : Plane) => thick ((s : Plane), L v)) =
      fun s v => flatDisc (edge s, L v) := fun L =>
    funext fun s => funext fun v => thick_eq_flatDisc (edge s) (L v)
  change InduceSameFramingIn Wall (fun (s : UnitCircle) v => thick ((s : Plane), id v))
    (fun s v => thick ((s : Plane), A v)) at h
  rw [e id, e A] at h
  exact h

/-- The turning about the circle, read in the plane: `(r - 1, z₃)` for the scale `r`. -/
def turning (z : EuclideanHalfSpace 4) : Plane := !₂[scale z.1 - 1, z.1 3]

/-- The turning is continuous. -/
theorem continuous_turning : Continuous turning := by
  unfold turning scale
  fun_prop

/-- On the wall the turning vanishes on the circle alone. -/
theorem exists_eq_of_turning_eq_zero {z : EuclideanHalfSpace 4} (hz : z ∈ Wall)
    (h0 : turning z = 0) : ∃ s : UnitCircle, flatDisc (edge s, 0) = z := by
  have hs : scale z.1 = 1 := by
    simpa [turning, sub_eq_zero] using congrArg (fun w : Plane => w 0) h0
  have h3 : z.1 3 = 0 := by simpa [turning] using congrArg (fun w : Plane => w 1) h0
  have hp : thickCoord (thickInv z.1) = z.1 := thickCoord_thickInv (by rw [hs]; exact one_pos)
  have h2 : (thickInv z.1).2 = 0 := PiLp.ext fun i => by fin_cases i <;> simp [thickInv, hs, h3]
  have h1 : (thickInv z.1).1 ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, ← thickCoord_zero_eq_zero_iff (p := thickInv z.1), hp]
    exact Manifold.HalfSpace.mem_boundary_iff.1 hz
  refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
  show thickCoord ((thickInv z.1).1, 0) = z.1
  rw [← h2]
  exact hp

/-- The turning of a pushoff in the coordinates of the flat disc. -/
theorem turning_flatDisc (s : UnitCircle) (w : Plane) :
    turning (flatDisc (edge s, w)) = !₂[Real.exp (w 0) - 1, w 1] := by
  show !₂[scale (thickCoord ((s : Plane), w)) - 1, thickCoord ((s : Plane), w) 3] = _
  rw [scale_thickCoord, thickCoord_three]

/-- The segments from `(exp (t s₀) - 1, t s₁)` to `s` miss the origin. -/
theorem segment_ne_zero {t : ℝ} (ht : 0 < t) (u : unitInterval) (s : UnitCircle) :
    (u : ℝ) • (!₂[Real.exp (t * (s : Plane) 0) - 1, t * (s : Plane) 1] : Plane) +
      (1 - (u : ℝ)) • (s : Plane) ≠ 0 := by
  intro h0
  have hs : (s : Plane) 0 ^ 2 + (s : Plane) 1 ^ 2 = 1 := by
    rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 s.2, one_pow]
  have e0 : (u : ℝ) * (Real.exp (t * (s : Plane) 0) - 1) +
      (1 - (u : ℝ)) * (s : Plane) 0 = 0 := congrArg (fun w : Plane => w 0) h0
  have e1 : (u : ℝ) * (t * (s : Plane) 1) + (1 - (u : ℝ)) * (s : Plane) 1 = 0 :=
    congrArg (fun w : Plane => w 1) h0
  have hu : 0 < (u : ℝ) * t + (1 - (u : ℝ)) := by
    rcases eq_or_lt_of_le u.2.1 with h1 | h1
    · rw [← h1]; norm_num
    · nlinarith [u.2.2, mul_pos h1 ht]
  have hs1 : (s : Plane) 1 = 0 :=
    (mul_eq_zero.1
      (show ((u : ℝ) * t + (1 - (u : ℝ))) * (s : Plane) 1 = 0 by linarith)).resolve_left
      hu.ne'
  have hs0 : (s : Plane) 0 ≠ 0 := fun h => by rw [h, hs1] at hs; norm_num at hs
  have he := Real.add_one_le_exp (t * (s : Plane) 0)
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h1 : Real.exp (t * (s : Plane) 0) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    rcases eq_or_lt_of_le u.2.1 with h2 | h2
    · rw [← h2] at e0; linarith
    · nlinarith [u.2.2]
  · rcases eq_or_lt_of_le u.2.1 with h2 | h2
    · rw [← h2] at e0; linarith
    · nlinarith [u.2.2, mul_pos ht hpos]

/-- The map `s ↦ (exp (t s₀) - 1, t s₁)` of the circle to the punctured plane turns once. -/
theorem not_nullhomotopic_turning {t : ℝ} (ht : 0 < t) (g : C(UnitCircle, ({0}ᶜ : Set Plane)))
    (hg : ∀ s, (g s : Plane) = !₂[Real.exp (t * (s : Plane) 0) - 1, t * (s : Plane) 1]) :
    ¬ g.Nullhomotopic := by
  rintro ⟨y, hy⟩
  have hm : ∀ p : unitInterval × UnitCircle,
      (p.1 : ℝ) • (g p.2 : Plane) + (1 - (p.1 : ℝ)) • (p.2 : Plane) ∈ ({0}ᶜ : Set Plane) :=
    fun p h => segment_ne_zero ht p.1 p.2 (by rw [← hg]; exact h)
  refine Brouwer.not_nullhomotopic_sphereToComplZero (E := Plane) ⟨y, ?_⟩
  refine ContinuousMap.Homotopic.trans ⟨
    { toFun := fun p => ⟨_, hm p⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun s => Subtype.ext (by simp [Brouwer.sphereToComplZero])
      map_one_left := fun s => Subtype.ext (by simp) }⟩ hy

/-- **A twisted framing is another framing**: its pushoff turns once about the circle. -/
theorem not_induceSameFramingIn_twist :
    ¬ InduceSameFramingIn Wall (fun (s : UnitCircle) v => flatDisc (edge s, v))
      (fun s v => flatDisc (edge s, twist s v)) := by
  rintro ⟨-, h⟩
  have ht : Tendsto (fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t) (𝓝[>] 0)
      (𝓝[≠] (0 : Plane)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' ((PiLp.continuous_toLp 2 _).comp (continuous_single (0 : Fin 2)))
        0 0 (PiLp.ext fun i => by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ne_of_gt ht
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht0, H, hends, hH⟩ :=
    (hev.and (ht.eventually (h univ isOpen_univ (subset_univ _)))).exists
  have hne : ∀ p, turning (H p) ∈ ({0}ᶜ : Set Plane) := fun p h0 =>
    (hH p).2 (exists_eq_of_turning_eq_zero (hH p).1.2 h0)
  let Q : C(UnitCircle × unitInterval, ({0}ᶜ : Set Plane)) :=
    ⟨fun p => ⟨turning (H p), hne p⟩, (continuous_turning.comp H.continuous).subtype_mk _⟩
  let g : C(UnitCircle, ({0}ᶜ : Set Plane)) := Q.comp ⟨fun s => (s, 1), by fun_prop⟩
  refine not_nullhomotopic_turning (ht0 : (0 : ℝ) < t) g (fun s => ?_) ?_
  · show turning (H (s, 1)) = _
    rw [(hends s).2, turning_flatDisc]
    simp [twist, mul_comm]
  · have hv₀ : ∀ s : UnitCircle, turning (H (s, 0)) = !₂[Real.exp t - 1, 0] := fun s => by
      rw [(hends s).1, turning_flatDisc]
      simp
    refine ⟨⟨!₂[Real.exp t - 1, 0], fun h0 => ?_⟩, ⟨
      { toFun := fun p => Q (p.2, unitInterval.symm p.1)
        continuous_toFun := Q.continuous.comp (by fun_prop)
        map_zero_left := fun s => by simp [g]
        map_one_left := fun s => Subtype.ext (by simpa [Q] using hv₀ s) }⟩⟩
    have h1 := congrArg (fun w : Plane => w 0) (h0 : !₂[Real.exp t - 1, 0] = (0 : Plane))
    have ht' : (0 : ℝ) < t := ht0
    simp [sub_eq_zero, ht'.ne'] at h1

/-- In `S¹ × ℝ²` the tube turned once is another framing of the core. -/
theorem not_induceSameFramingIn_solidTorus :
    ¬ InduceSameFramingIn (univ : Set (Circle × Plane)) (fun s v => (s, v))
      (fun s v => (s, planeOfComplex ((s : ℂ) * planeOfComplex.symm v))) :=
  TopManifold.not_induceSameFramingIn_twist

/-- Pushoffs of two different parametrisations of the circle do not induce one framing. -/
theorem not_induceSameFramingIn_reversed :
    ¬ InduceSameFramingIn Wall (fun (s : UnitCircle) v => flatDisc (edge s, v))
      (fun s v => flatDisc (edge (-s), v)) := by
  rintro ⟨h, -⟩
  have h1 := congrArg (fun q : Disc × Plane => (q.1 : Plane) 0)
    (isOpenEmbedding_flatDisc.injective (h ⟨EuclideanSpace.single 0 1, by simp⟩))
  simp [edge] at h1
  linarith

/-- **The standard disc has the framed boundary of the paraboloid**, in any linear coordinates of
its normal plane. -/
theorem hasFramedBoundaryOf_disc (A : Plane ≃L[ℝ] Plane) :
    HasFramedBoundaryOf (fun p : Disc × Plane => flatDisc (p.1, A p.2)) disc :=
  have : T2Space (EuclideanHalfSpace 4) := Topology.IsEmbedding.subtypeVal.t2Space
  DiscEmbedding.hasFramedBoundaryOf_of_eq_thickening injOn_disc_sphere
    (Manifold.HalfSpace.DiscModel.isNormalThickening_thick_linear A) one_pos
    fun s v _ => (thick_eq_flatDisc (edge s) (A v)).symm

/-- Turned half round the disc has another boundary curve. -/
theorem not_hasFramedBoundaryOf_turned :
    ¬ HasFramedBoundaryOf
      (fun p : Disc × Plane =>
        flatDisc (⟨-p.1.1, by
          rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 p.1.2⟩, p.2))
      disc := by
  rintro ⟨h, -⟩
  have h1 := congrArg (fun z : EuclideanHalfSpace 4 => z.1 1)
    (h ⟨EuclideanSpace.single 0 1, by simp⟩)
  simp [flatDisc, show disc (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
    thick (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0) from rfl,
    val_thick (p := (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0)) (by simp)] at h1
  linarith

/-- The disc with the fibre over `x` multiplied by `x`: over the circle the fibre turns once. -/
def twistedDisc (p : Disc × Plane) : EuclideanHalfSpace 4 :=
  flatDisc (p.1, !₂[(p.1 : Plane) 0 * p.2 0 - (p.1 : Plane) 1 * p.2 1,
    (p.1 : Plane) 1 * p.2 0 + (p.1 : Plane) 0 * p.2 1])

/-- A framing turned once is not the one induced by the paraboloid. -/
theorem not_hasFramedBoundaryOf_twisted : ¬ HasFramedBoundaryOf twistedDisc disc := by
  rintro ⟨-, -, h⟩
  have h1 := h thick Manifold.HalfSpace.DiscModel.isNormalThickening_thick
  have e : (fun (s : UnitCircle) (v : Plane) => thick ((s : Plane), v)) =
      fun s v => flatDisc (edge s, v) :=
    funext fun s => funext fun v => thick_eq_flatDisc (edge s) v
  rw [e] at h1
  exact not_induceSameFramingIn_twist h1

/-- In `S¹ × S²` the tube turned once is another framing of `S¹ × N`, though its pushoffs are
homotopic to the standard ones in the complement of that curve: the homotopy must stay near. -/
theorem not_induceSameFramingIn_sphere :
    ¬ InduceSameFramingIn (univ : Set (Circle × SphereTube.RoundSphere)) SphereTube.tube
      SphereTube.turnedTube := by
  rintro ⟨-, h⟩
  obtain ⟨v, H, he, hm⟩ :=
    (h SphereTube.upper SphereTube.isOpen_upper SphereTube.range_tube_zero_subset).exists
  refine TopManifold.false_of_homotopy_const_mul (c := SphereTube.planar (SphereTube.tube 1 v))
    ⟨fun p => SphereTube.planar (H (p.2, p.1)),
      SphereTube.continuous_planar.comp (H.continuous.comp (by fun_prop))⟩
    (fun p => SphereTube.planar_ne_zero (hm (p.2, p.1)).1.1 (hm (p.2, p.1)).2)
    (fun z => ?_) fun z => ?_
  · show SphereTube.planar (H (z, 0)) = _
    rw [(he z).1]
    rfl
  · show SphereTube.planar (H (z, 1)) = _
    rw [(he z).2, SphereTube.planar_turnedTube z 1]

/-- The framed boundary depends only on what the flat disc does over the circle. -/
theorem hasFramedBoundaryOf_congr {e e' : Disc × Plane → EuclideanHalfSpace 4}
    {f : Plane → EuclideanHalfSpace 4} (h : ∀ s v, e' (edge s, v) = e (edge s, v))
    (he : HasFramedBoundaryOf e f) : HasFramedBoundaryOf e' f := by
  refine ⟨fun s => (h s 0).trans (he.1 s), he.2.1, fun F hF => ?_⟩
  have hfun : (fun (s : UnitCircle) v => e' (edge s, v)) = fun s v => e (edge s, v) :=
    funext fun s => funext fun v => h s v
  exact (congrArg (InduceSameFramingIn Wall fun (s : UnitCircle) v => F (s, v)) hfun).mpr
    (he.2.2 F hF)

/-- A flat disc may differ from the immersed disc inside and have its framed boundary. -/
theorem exists_hasFramedBoundaryOf_core_ne :
    ∃ e : Disc × Plane → EuclideanHalfSpace 4, IsFlatDiscEmbedding e ∧
      HasFramedBoundaryOf e disc ∧ ∃ x : Disc, e (x, 0) ≠ disc x := by
  refine ⟨flatDisc ∘ bend, ⟨isOpenEmbedding_flatDisc.comp bend.isOpenEmbedding,
    fun p => flatDisc_mem_boundary_iff (bend p)⟩, ?_, ⟨0, by simp⟩, fun h => ?_⟩
  · exact hasFramedBoundaryOf_congr (fun s v => congrArg flatDisc (bend_edge s v))
      (hasFramedBoundaryOf_disc (ContinuousLinearEquiv.refl ℝ Plane))
  · have h' : flatDisc (bend (⟨0, by simp⟩, 0)) = flatDisc (⟨0, by simp⟩, 0) :=
      h.trans (thick_eq_flatDisc ⟨0, by simp⟩ 0)
    have h1 := congrArg (fun p : Disc × Plane => p.2 0) (isOpenEmbedding_flatDisc.injective h')
    simp [bend] at h1

/-- A disc without a normal thickening has no framed boundary to compare with. -/
theorem not_hasFramedBoundaryOf_broken : ¬ HasFramedBoundaryOf flatDisc broken := by
  rintro ⟨-, ⟨F, hF⟩, -⟩
  exact not_isNormalThickening_broken F hF

end TopManifold.FlatDiscSanity

end
