/-
Tests for closures of knot exteriors.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Exists
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.ClosureGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AttachedProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappingTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCapping
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected
import Canon.Lemmas.Sutured.CappingDiffeomorph
import Canon.Lemmas.Sutured.KnotExteriorCurve
import Canon.Lemmas.Sutured.TorusFactor
import Canon.Models.GaugeAnalysis.PreferredClosure.GenusTwoClosure
import Canon.Sutured.KnotClosure
import Canon.Sutured.KnotClosure.Models.PageClosure
import Canon.Sutured.KnotClosure.Models.TorusTwist
import Canon.Sutured.Models.EuclideanTorusClosure
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Tests for closures of knot exteriors

The great circle has such data: the solid torus closed up on the three-torus by an annulus, with
the torus of height `-1` as surface, a meridian of the annulus as non-separating curve and the
hemisphere capped off by a segment.  So has every knot of the 3-sphere, with an annulus: the closed
manifold is the exterior with the product of a punctured torus and a circle attached, as in the
source.  The surface of the closure is a torus exactly when an annulus closes up the exterior, and
the great circle also has a closure of genus two.  In all data the knot lies on the Seifert surface
and outside the exterior, there are two boundary circles of the auxiliary surface, and the dual of
the capped surface turns once around a meridian.  So neither the dual of the surface of the closure
nor the conjugate of the longitude can take its place.

The attached piece is given up to diffeomorphisms over the exterior, and so is the class of the
capped surface: a twist of the three-torus changes it, and in the closure by an annulus any two
cappings correspond by such a twist.

In other 3-manifolds a knot may bound no surface.  Then nothing is capped off, and the closure is
still there.
-/

namespace Sutured.KnotClosureSanity

open scoped Manifold ContDiff
open Set Topology EuclideanTorus FurtherProofs

noncomputable section

/-- The 3-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Example. The great circle with its standard exterior, closure and capped hemisphere. -/
def greatCircle : KnotClosure Knot.SphereTube.greatCircle where
  M := SolidTorus
  orientationM := _
  sutures := SolidTorus.sutures
  inclusion := SolidTorus.val
  isKnotExterior := KnotExteriorSanity.isKnotExterior_solidTorus
  Y := Torus
  orientation := _
  closure := torusClosure
  genus_pos := genus_torusClosure.symm ▸ one_pos
  hasNonseparatingCurve := hasNonseparatingCurve_torusClosure
  seifertSurface := KnotExteriorSanity.hemisphere
  cappedDual := longitudeDual
  isSeifertCapping := isSeifertCapping_longitudeDual

/-- Example. The great circle has data of genus one whose capped dual is the longitude. -/
theorem exists_genus_one :
    ∃ C : KnotClosure Knot.SphereTube.greatCircle, C.closure.genus = 1 :=
  ⟨greatCircle, genus_torusClosure⟩

/-- Agreement with the source. **Every knot of the 3-sphere has the closure `Y₁`**: an annulus
closes up its exterior, the two edges of each meridional annulus go to one curve, and the surface is
a torus. -/
theorem exists_annulus (K : Knot.Link (𝓡 3) S3 1) :
    ∃ C : KnotClosure K, C.closure.genusT = 0 ∧ C.closure.genus = 1 ∧
      ∀ i z, C.closure.inclM (C.sutures.collar i (z, 1)) =
        C.closure.inclM (C.sutures.collar i (z, -1)) :=
  have ⟨C, hg, hT, h⟩ := GaugeAnalysis.KnotClosure.exists_knotClosure K
  ⟨C, hT, hg, h⟩

/-- Agreement with the source. **The closure `Y₁` is the exterior with `F × S¹` attached**, for a
torus `F` with one hole: the circles `{p} × S¹` are attached to meridians and the boundary of `F` to
the longitudes of the Seifert surface `Σ`.  The closed-up surface is `Σ` together with `F × {1}`. -/
theorem exists_attached (K : Knot.Link (𝓡 3) S3 1) :
    ∃ (C : KnotClosure K) (T : Knot.Tube K) (F : Set (Circle × Circle)) (δ : Circle → F)
      (i : T.exterior → C.Y) (k : F × Circle → C.Y),
      C.closure.genusT = 0 ∧ Surface.IsOfType F 1 1 0 ∧ range δ = TopManifold.boundary 2 F ∧
        IsEmbedding i ∧ (∀ x h, C.closure.inclM x = i ⟨C.inclusion x, h⟩) ∧ IsEmbedding k ∧
        range i ∪ range k = univ ∧ range i ∩ range k = k '' (range δ ×ˢ univ) ∧
        (∀ t (z : Circle) h, i ⟨T 0 (t, z), h⟩ = k (δ (Circle.exp t), z)) ∧
        {y | C.cappedDual y = 1} = i '' {y | y.1 ∈ C.seifertSurface} ∪ range fun x => k (x, 1) := by
  obtain ⟨T, F, δ, θ, h⟩ := InstantonKnot.exists_isSeifertMap K
  exact ⟨InstantonKnot.seifertClosure h, _, _, InstantonKnot.puncturedTorusCircle,
    InstantonKnot.thinExterior T, InstantonKnot.attachedProduct T, rfl,
    InstantonKnot.isOfType_puncturedTorus, InstantonKnot.range_puncturedTorusCircle,
    InstantonKnot.isEmbedding_thinExterior T,
    fun x hx => InstantonKnot.inclM_eq_thinExterior T x hx,
    (InstantonKnot.isClosedEmbedding_attachedProduct T).isEmbedding,
    InstantonKnot.range_thinExterior_union T, InstantonKnot.range_thinExterior_inter T,
    InstantonKnot.thinExterior_apply T, h.setOf_cappedDual_eq_union⟩

/-- Property. **The closed-up surface of `Y₁` is unique up to a diffeomorphism.**  The arc over
which a Seifert surface is capped off may wind round the annulus, and then the closed surface has
another class.  But for every knot of the 3-sphere, whatever Seifert surface is capped off in
whatever way, a diffeomorphism of the closed manifold carries the dual to the given one, up to
homotopy.  It fixes the exterior, and it keeps the orientation and the surface of the closure. -/
theorem exists_forall_isSeifertCapping (K : Knot.Link (𝓡 3) S3 1) :
    ∃ C : KnotClosure K, C.closure.genusT = 0 ∧
      (∀ i z, C.closure.inclM (C.sutures.collar i (z, 1)) =
        C.closure.inclM (C.sutures.collar i (z, -1))) ∧
      ∀ F θ, C.closure.IsSeifertCapping K C.inclusion F θ →
        ∃ Φ : C.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C.Y, C.orientation.Preserves C.orientation Φ ∧
          (∀ x, Φ (C.closure.inclM x) = C.closure.inclM x) ∧
          (∀ y, C.closure.dual (Φ y) = C.closure.dual y) ∧
          ∃ f : C(C.Y, ℝ), ∀ y, C.cappedDual (Φ y) = θ y * Complex.exp (f y * Complex.I) := by
  obtain ⟨T, F, δ, θ, h⟩ := InstantonKnot.exists_isSeifertMap K
  have : ConnectedSpace (GaugeAnalysis.KnotClosure.Closed T) :=
    InstantonKnot.connectedSpace_knotClosure (InstantonKnot.seifertClosure h)
  refine ⟨InstantonKnot.seifertClosure h, rfl, InstantonKnot.inclM_collar_seifertClosure h,
    fun F' η hη => ?_⟩
  obtain ⟨k, f, hf, hk⟩ := InstantonKnot.exists_twist_of_isSeifertCapping h hη
  exact ⟨GaugeAnalysis.KnotClosure.twistClosed T k, GaugeAnalysis.KnotClosure.preserves_twistClosed k _,
    GaugeAnalysis.KnotClosure.twistClosed_inclM k, GaugeAnalysis.KnotClosure.surfaceDual_twistClosed k,
    ⟨f, continuousOn_univ.1 hf⟩, fun y => hk y trivial⟩

/-- Example. The great circle has a closure of genus two, as monopole homology needs it; its
auxiliary surface is no annulus. -/
theorem exists_closure_genus_two :
    ∃ C : KnotClosure Knot.SphereTube.greatCircle, C.closure.genus = 2 ∧ C.closure.genusT ≠ 0 :=
  let ⟨C, h0, h2, _⟩ := GaugeAnalysis.GenusTwoModel.exists_genusT_ne_zero
  ⟨C, h2, h0⟩

/-- Property. The surface of the closure has one handle more than the auxiliary surface, so it is a
torus exactly for an annulus. -/
theorem genus_eq_one_iff {K : Knot.Link (𝓡 3) S3 1} (C : KnotClosure K) :
    C.closure.genus = 1 ↔ C.closure.genusT = 0 := by
  rw [GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one]
  omega

/-- Property. The knot lies on the Seifert surface and off the exterior, and the auxiliary
surface has two boundary circles. -/
theorem knot_position {K : Knot.Link (𝓡 3) S3 1} (C : KnotClosure K) (t : ℝ) :
    K 0 t ∈ C.seifertSurface ∧ K 0 t ∉ range C.inclusion ∧ C.sutures.numAnnuli = 2 := by
  obtain ⟨T, a, -, ⟨-, hr⟩, -⟩ := C.isSeifertCapping
  obtain ⟨-, -, -, -, -, hn, -⟩ := C.isKnotExterior
  exact ⟨KnotExteriorSanity.core_mem_of_meetsTubeInRadii T hr t,
    KnotExteriorSanity.disjoint_knot C.isKnotExterior t, hn⟩

/-- Property. Along every meridian of some positive tube with the given exterior the dual of the
capped surface turns once. -/
theorem exists_turns {K : Knot.Link (𝓡 3) S3 1} (C : KnotClosure K) :
    ∃ T : Knot.Tube K, range C.inclusion = T.exterior ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        SuturedManifold.TurnsPositively T C.inclusion fun x =>
          C.cappedDual (C.closure.inclM x) := by
  obtain ⟨T, -, ⟨hr, hT⟩, -, -, -, ht⟩ := C.isSeifertCapping
  exact ⟨T, hr, hT, ht⟩

/-- Non-example. Some data on the great circle have a capped dual whose conjugate, the class of
the capped surface with the other orientation, turns positively around no meridian. -/
theorem exists_not_conj :
    ∃ C : KnotClosure Knot.SphereTube.greatCircle, ∀ T : Knot.Tube Knot.SphereTube.greatCircle,
      range C.inclusion = T.exterior → T.PreservesOrientation (Manifold.sphereOrientation 3) →
        ¬ SuturedManifold.TurnsPositively T C.inclusion
          fun x => (starRingEnd ℂ) (C.cappedDual (C.closure.inclM x)) :=
  ⟨greatCircle, fun T hr hT => EuclideanTorus.not_conj T hr hT⟩

/-- Non-example. Some data on the great circle have a closure whose dual turns around no meridian,
so it is another class than the capped surface. -/
theorem exists_not_closureDual :
    ∃ C : KnotClosure Knot.SphereTube.greatCircle, ∀ T : Knot.Tube Knot.SphereTube.greatCircle,
      range C.inclusion = T.exterior → T.PreservesOrientation (Manifold.sphereOrientation 3) →
        ¬ SuturedManifold.TurnsPositively T C.inclusion
          fun x => C.closure.dual (C.closure.inclM x) :=
  ⟨greatCircle, fun T hr hT => EuclideanTorus.not_closureDual T hr hT⟩

/-- Example. The great circle has data whose inclusion is smooth and preserves orientation. -/
theorem exists_preserves :
    ∃ C : KnotClosure Knot.SphereTube.greatCircle, ContMDiff (𝓡∂ 3) (𝓡 3) ∞ C.inclusion ∧
      C.orientationM.Preserves (Manifold.sphereOrientation 3) C.inclusion :=
  ⟨greatCircle, SolidTorus.contMDiff_val, SolidTorus.preserves_val⟩

/-- Property. The great circle has data, and off the corners the exterior has in the closed manifold
the orientation which it has in the manifold of the knot. -/
theorem nonempty_and_preservesAt_inclM :
    Nonempty (KnotClosure Knot.SphereTube.greatCircle) ∧
      ∀ {K : Knot.Link (𝓡 3) S3 1} (C : KnotClosure K), ∀ x ∉ C.sutures.corners,
        C.orientationM.PreservesAt C.orientation C.closure.inclM x :=
  ⟨⟨greatCircle⟩, fun C x hx =>
    have ⟨b, b', hb, hb', h⟩ := C.closure.positive x hx
    Manifold.Orientation.preservesAt_of_basis rfl b hb b' hb' fun i => (h i).symm⟩

/-- Agreement with the source. The source attaches `F × S¹` along its boundary, and so up to
diffeomorphisms that are the identity on the exterior.  The class of the capped surface is meant up
to these, too: **a twist of the closed manifold over the exterior of the great circle carries the
capped hemisphere to a capping of it that is not homotopic**, as its strip winds once round the
auxiliary annulus. -/
theorem exists_twist : ∃ (C : KnotClosure Knot.SphereTube.greatCircle)
    (Φ : C.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C.Y), C.orientation.Preserves C.orientation Φ ∧
      (∀ x, Φ (C.closure.inclM x) = C.closure.inclM x) ∧
      C.closure.IsSeifertCapping Knot.SphereTube.greatCircle C.inclusion C.seifertSurface
        (C.cappedDual ∘ Φ) ∧
      ¬ ∃ f : C.Y → ℝ, Continuous f ∧
        ∀ y, C.cappedDual (Φ y) = C.cappedDual y * Complex.exp (f y * Complex.I) :=
  ⟨greatCircle, twist, preserves_twist _, twist_inclM,
    isSeifertCapping_longitudeDual.comp_diffeomorph twist twist_inclM annulusTwist twist_inclT,
    not_homotopic_twist⟩

/-- Non-example. No data have the ball with one suture as exterior. -/
theorem not_ball (K : Knot.Link (𝓡 3) S3 1) (C : KnotClosure K) :
    C.sutures.numAnnuli ≠ Test.ballSutured.numAnnuli := by
  rw [(knot_position C 0).2.2]
  show (2 : ℕ) ≠ 1
  norm_num

end

end Sutured.KnotClosureSanity

namespace Supplements.KnotClosureSanity

open scoped Manifold ContDiff
open Set Sutured

/-! ### Knots of other manifolds -/

section

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- Property. The knot lies off the exterior, whether it bounds a surface or not. -/
theorem notMem_range_inclusion (C : KnotClosure K oZ) (t : ℝ) : K 0 t ∉ range C.inclusion :=
  KnotExteriorSanity.disjoint_knot C.isKnotExterior t

/-- Property. The two conditions on the auxiliary surface exclude no closure of the exterior: all of
them have positive genus and a non-separating curve. -/
theorem genus_pos_and_hasNonseparatingCurve [T2Space Z] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {j : M → Z}
    (h : γ.IsKnotExterior K j oZ) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    {oY : Manifold.Orientation (𝓡 3) Y} (C : γ.Closure oY) :
    0 < C.genus ∧ C.HasNonseparatingCurve :=
  ⟨GaugeAnalysis.PreferredClosure.genus_eq_of_isKnotExterior h C ▸ by omega, h.hasNonseparatingCurve C⟩

/-- Property. Nothing more is asked of the closure or of the Seifert surface: **every closure of the
exterior and every Seifert surface capped off in it occur**, of whatever genus they are. -/
theorem exists_of_isSeifertCapping [T2Space Z] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {j : M → Z} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {F : Set Z}
    {θ : Y → ℂ} (h : C.IsSeifertCapping K j F θ oZ) :
    ∃ D : KnotClosure K oZ, D.closure.genus = C.genus ∧ D.seifertSurface = F :=
  have ⟨_, _, _, ⟨⟨hj, hF⟩, _⟩, _⟩ := h
  have hC := genus_pos_and_hasNonseparatingCurve hj C
  ⟨{ M := M, orientationM := o, sutures := γ, inclusion := j
     Y := Y, orientation := oY, closure := C, seifertSurface := F, cappedDual := θ
     isKnotExterior := hj
     genus_pos := hC.1
     hasNonseparatingCurve := hC.2
     isSeifertCapping := h
     eq_empty := fun hK => (hK F hF).elim }, rfl, rfl⟩

/-- Property. A diffeomorphism of the closed manifold that is the identity on the exterior carries
the capped surface to a capped surface, if it comes on the attached piece from a homeomorphism of
the auxiliary surface. -/
theorem isSeifertCapping_comp_diffeomorph [Fact (∃ F, Knot.IsSeifertSurface K F)]
    (C : KnotClosure K oZ) (Φ : C.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C.Y)
    (hM : ∀ x, Φ (C.closure.inclM x) = C.closure.inclM x) (ψ : C.closure.T ≃ₜ C.closure.T)
    (hT : ∀ t y, Φ (C.closure.inclT (t, y)) = C.closure.inclT (t, ψ y)) :
    C.closure.IsSeifertCapping K C.inclusion C.seifertSurface (C.cappedDual ∘ Φ) oZ :=
  C.isSeifertCapping.comp_diffeomorph Φ hM ψ hT

/-- Property. The dual of the capped surface is a map to the circle, whether the knot bounds a
surface or not. -/
theorem norm_cappedDual (C : KnotClosure K oZ) (y : C.Y) : ‖C.cappedDual y‖ = 1 := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨-, -, -, -, -, ⟨-, h, -⟩, -⟩ := C.isSeifertCapping
    exact h y
  · rw [(C.eq_empty (not_exists.1 hK)).2 y, norm_neg, norm_one]

/-- Property. The surface of a closure is a Seifert surface if the knot bounds one, and empty
otherwise. -/
theorem isSeifertSurface_iff (C : KnotClosure K oZ) :
    (Knot.IsSeifertSurface K C.seifertSurface ↔ ∃ F, Knot.IsSeifertSurface K F) ∧
      (C.seifertSurface = ∅ ↔ ∀ F, ¬ Knot.IsSeifertSurface K F) := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨-, -, -, ⟨⟨-, hF⟩, -⟩, -⟩ := C.isSeifertCapping
    exact ⟨iff_of_true hF hK, iff_of_false (fun h => Knot.not_isSeifertSurface_empty (h ▸ hF))
      (not_forall_not.2 hK)⟩
  · have h := not_exists.1 hK
    exact ⟨iff_of_false (h _) hK, iff_of_true (C.eq_empty h).1 h⟩

/-- Property. The homology is split by a surface exactly if the knot bounds one: the fibre over `1`
of the dual is empty if and only if the knot bounds no surface. -/
theorem cappedDual_fibre_eq_empty_iff (C : KnotClosure K oZ) :
    {y | C.cappedDual y = 1} = ∅ ↔ ∀ F, ¬ Knot.IsSeifertSurface K F := by
  constructor
  · intro h F hF
    have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨⟨F, hF⟩⟩
    obtain ⟨-, a, -, -, -, ⟨-, -, h1, -⟩, -⟩ := C.isSeifertCapping
    exact h.le ((h1 _).2 (Or.inr ⟨(⟨0, by norm_num⟩, a 0), ⟨0, rfl⟩, rfl⟩))
  · intro h
    refine eq_empty_of_forall_notMem fun y (hy : C.cappedDual y = 1) => ?_
    rw [(C.eq_empty h).2 y] at hy
    norm_num at hy

/-- Property. A Seifert surface of genus `g` is capped off to a closed surface of genus `g + 1`, as
it is closed up by one strip. -/
theorem isOfType_cappedDual [T2Space Z] (C : KnotClosure K oZ) {g : ℕ}
    (hg : Surface.IsOfType C.seifertSurface g 1 0) :
    Surface.IsOfType {y | C.cappedDual y = 1} (g + 1) 0 0 := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    exact FurtherProofs.InstantonKnot.isOfType_of_isSeifertCapping C.isSeifertCapping hg
  · obtain ⟨x⟩ := hg.connectedSpace.toNonempty
    exact ((C.eq_empty (not_exists.1 hK)).1.le x.2).elim

end

/-- Example. Some knot has a closure with a torus with a hole as Seifert surface.  Capped off, it is
a surface of genus two. -/
theorem exists_genus_two : ∃ (Z : Type) (_ : TopologicalSpace Z)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1) (C : KnotClosure K oZ),
    Surface.IsOfType C.seifertSurface 1 1 0 ∧ Surface.IsOfType {y | C.cappedDual y = 1} 2 0 0 :=
  ⟨_, _, _, _, _, _, TorusBook.bookClosure, TorusBook.isOfType_page,
    isOfType_cappedDual _ TorusBook.isOfType_page⟩

/-- Example. **A knot that bounds no surface has a closure, too**, such as a circle factor of the
three-torus. -/
theorem exists_forall_not_isSeifertSurface : ∃ (Z : Type) (_ : TopologicalSpace Z)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1),
    (∀ F, ¬ Knot.IsSeifertSurface K F) ∧ Nonempty (KnotClosure K oZ) :=
  have ⟨_, hT⟩ := exists_tube_torusCircle (Manifold.FlatTorus.orientation 3)
  ⟨_, _, _, _, _, _, not_isSeifertSurface_torusCircle,
    ⟨bareClosure hT not_isSeifertSurface_torusCircle⟩⟩

end Supplements.KnotClosureSanity
