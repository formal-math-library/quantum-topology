import Canon.Lemmas.Lasagna.Transport.TangentCone
import Canon.Lemmas.Links2.LasagnaImage.Ball
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.BoundaryTangent

/-!
# Images of lasagna fillings under diffeomorphisms

Diffeomorphisms act on lasagna fillings: they move the balls and the surface.  Labels play no role
here, so the fillings of this file are skeins, that is, fillings without labels.

## Main definitions

* `Published2.LasagnaImage.Skein o bd L`: a lasagna filling without labels.
* `Published2.LasagnaImage.filling Φ hΦ hbd F`: the image of the lasagna filling `F` under the
  diffeomorphism `Φ`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Published2.LasagnaImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}

/-- The image of a ball under an orientation-preserving diffeomorphism: the parametrisation is
followed by the diffeomorphism. -/
def ball (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (b : Lasagna.Ball o) : Lasagna.Ball o' where
  toFun := Φ ∘ b.toFun
  exists_open' := by
    obtain ⟨U, hU, hb, h1, h2, h3, h4⟩ := b.exists_open'
    refine ⟨U, hU, hb, Φ.contMDiff.comp_contMDiffOn h1, Φ.injective.comp_injOn h2, fun p hp => ?_,
      fun p hp => ?_⟩
    · exact (hΦ _).comp (h3 p hp) (Φ.mdifferentiable (by simp) _)
        ((h1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    · exact (Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp) |>.1 (h4 p hp)

/-- The image of a surface under a diffeomorphism, with its orientation and framing. -/
def surface (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (S : Lasagna.Surface I W) : Lasagna.Surface I' W' where
  carrier := Φ '' S.carrier
  boundary := Φ '' S.boundary
  frames := Prod.map (tangentMap I I' Φ) (tangentMap I I' Φ) '' S.frames
  normal := tangentMap I I' Φ '' S.normal
  exists_parametrization' := by
    obtain ⟨F, _, _, _, _, _, oF, ι, ν, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      S.exists_parametrization'
    have hι : ∀ s, MDifferentiableAt (𝓡∂ 2) I ι s := fun s => h1.mdifferentiableAt (by simp)
    refine ⟨F, _, ‹_›, ‹_›, _, ‹_›, oF, Φ ∘ ι, tangentMap I I' Φ ∘ ν, Φ.contMDiff.comp h1,
      Φ.injective.comp h2, fun s v w h => h3 s ?_, ?_, fun s => ?_, fun s w h => h6 s w ?_, ?_, ?_, ?_, ?_⟩
    · have h' := injective_tangentMap Φ ((tangentMap_mk Φ (hι s) v).trans
        ((congrArg (Bundle.TotalSpace.mk _) h).trans (tangentMap_mk Φ (hι s) w).symm))
      exact eq_of_heq (Bundle.TotalSpace.mk.inj h').2
    · exact (Φ.contMDiff.contMDiff_tangentMap (by simp)).comp h4
    · exact congrArg Φ (h5 s)
    · refine injective_tangentMap Φ (h.trans ?_)
      exact (tangentMap_mk Φ (hι s) w).symm
    · rw [h7, Set.range_comp]
    · rw [h8, Set.image_comp]
    · rw [h9]
      ext p
      constructor
      · rintro ⟨_, ⟨s, b, hb, rfl⟩, rfl⟩
        exact ⟨s, b, hb, Prod.ext (tangentMap_mk Φ (hι s) _) (tangentMap_mk Φ (hι s) _)⟩
      · rintro ⟨s, b, hb, rfl⟩
        exact ⟨_, ⟨s, b, hb, rfl⟩, Prod.ext (tangentMap_mk Φ (hι s) _) (tangentMap_mk Φ (hι s) _)⟩
    · rw [h10, Set.range_comp]

/-- A lasagna filling of `(W, bd)` with input links `L i`, without labels (a *skein*): finitely many
disjoint balls in the interior of `W`, and a framed oriented surface properly embedded outside the
balls, which meets `∂W` transversely in the framed link `bd` and the sphere of the `i`-th ball
transversely in `L i`, and has no other boundary.

See more: ren-willis-khovanov-homology-exotic p.11 -/
structure Skein (o : Manifold.Orientation I W) (bd : Lasagna.OrientedFramedLink I W) {ι : Type}
    [Finite ι] (L : ι → Lasagna.SphereLink) where
  /-- The balls. -/
  ball : ι → Lasagna.Ball o
  /-- The surface. -/
  surface : Lasagna.Surface I W
  /-- Different balls are disjoint. -/
  disjoint' : Pairwise fun i j => Disjoint (ball i).image (ball j).image
  /-- The surface meets each ball in the image of its link only. -/
  inter_image' : ∀ i, surface.carrier ∩ (ball i).image = (ball i).sphereMap '' (L i).carrier
  /-- The surface crosses each sphere along its link. -/
  crosses' : ∀ i, surface.Crosses (ball i) (L i)
  /-- The surface meets the boundary of `W` in `bd`. -/
  inter_boundary' : surface.carrier ∩ I.boundary W = bd.carrier
  /-- At `bd`, (some vector pointing out of `W`, the direction of `bd`) is positive. -/
  crosses_boundary' : ∀ v ∈ bd.tangents, ∃ a : E,
    -a ∈ interior (posTangentConeAt (Set.range I) (extChartAt I v.proj v.proj)) ∧
    ((⟨v.proj, a⟩ : TangentBundle I W), v) ∈ surface.frames
  /-- The framing of the surface restricts to that of `bd`, which is tangent to `∂W`. -/
  framing_boundary' :
    bd.framing ⊆ {v ∈ surface.normal | v.2 ∈ Manifold.boundaryTangentSpace I v.1}
  /-- The surface has no boundary apart from the links. -/
  boundary_eq' : surface.boundary = bd.carrier ∪ ⋃ i, (ball i).sphereMap '' (L i).carrier

variable {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink}

/-- The image of a lasagna filling of `W` under an orientation-preserving diffeomorphism `Φ` from
`W` to `W'` that carries the link `bd` in the boundary of `W` to the link `bd'`: the images of its
balls and of its surface.  The links on the input spheres stay the same.

See more: mww-invariants-4-manifolds p.30 -/
def filling (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd')
    (F : Skein o bd L) : Skein o' bd' L where
  ball i := ball Φ hΦ (F.ball i)
  surface := surface Φ F.surface
  disjoint' i j hij := by
    have h := (Set.disjoint_image_iff Φ.injective).2 (F.disjoint' hij)
    rwa [Lasagna.Ball.image, Lasagna.Ball.image, ← Set.image_comp, ← Set.image_comp] at h
  inter_image' i := by
    have h := congrArg (Φ '' ·) (F.inter_image' i)
    simp only [Set.image_inter (show Function.Injective Φ from Φ.injective), Lasagna.Ball.image,
      ← Set.image_comp] at h
    exact h
  crosses' i := by
    obtain ⟨h1, h2, h3⟩ := F.crosses' i
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · have h := congrArg (Φ '' ·) h1
      simp only [Set.image_inter (show Function.Injective Φ from Φ.injective), ← Set.image_comp,
        ← Set.range_comp] at h
      exact h
    · obtain ⟨a, ha, h⟩ := h2 v hv
      refine ⟨a, ha, _, h, Prod.ext ?_ ?_⟩
      · exact tangentMap_mk Φ (mdifferentiableAt_ball _ (sphere_subset_closedBall v.proj.2)) a
      · exact tangentMap_mk Φ (mdifferentiableAt_sphereMap _ v.proj) v.2
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, h3 ⟨v, hv, rfl⟩, tangentMap_mk Φ (mdifferentiableAt_sphereMap _ v.proj) v.2⟩
  inter_boundary' := by
    rw [carrier_eq_image hbd, ← F.inter_boundary',
      Set.image_inter (show Function.Injective Φ from Φ.injective), Φ.image_boundary (by simp)]
    rfl
  crosses_boundary' v hv := by
    rw [← hbd.1] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨a, ha, h⟩ := F.crosses_boundary' u hu
    exact ⟨mfderiv I I' Φ u.proj a, map_neg (mfderiv I I' Φ u.proj) a ▸
      Φ.mapsTo_interior_posTangentConeAt u.proj ha, _, h, rfl⟩
  framing_boundary' := by
    rw [← hbd.2]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := F.framing_boundary' hv
    have hb : Set.MapsTo Φ (I.boundary W) (I'.boundary W') :=
      Set.mapsTo_iff_image_subset.2 (Φ.image_boundary (by simp)).subset
    exact ⟨⟨v, h1, rfl⟩, FurtherNotions.BoundaryTangent.mfderiv_mem Φ.contMDiff hb h2⟩
  boundary_eq' := by
    have h := congrArg (Φ '' ·) F.boundary_eq'
    simp only [Set.image_union, Set.image_iUnion, ← Set.image_comp] at h
    exact h.trans (congrArg (· ∪ _) (carrier_eq_image hbd).symm)

end Published2.LasagnaImage
