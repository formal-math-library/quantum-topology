import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# A triangulation as a map on the ambient space

The homeomorphism of a triangulation, extended to the ambient normed space, is a bijection of the
space of the complex onto the triangulated space, continuous on each face, and a compact set meets
the images of finitely many faces only.

## Main results

* `SpaceTriangulation.exists_map`
-/

open Set Filter Topology
open Geometry (SimplicialComplex)
open Canon

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- A compact part of the polyhedron meets the open faces of finitely many faces only. -/
theorem finite_openFace_meet_of_isCompact {C : Set K.Polyhedron}
    (hC : IsCompact C) :
    {r ∈ K.faces | ∃ y ∈ C, y.1 ∈ openFace r}.Finite := by
  classical
  set D := {r ∈ K.faces | ∃ y ∈ C, y.1 ∈ openFace r}
  choose y hyC hy using fun r : D => r.2.2
  have hinj : Function.Injective y := fun r r' h =>
    Subtype.ext (face_eq_of_mem_openFace r.2.1 r'.2.1 (hy r) (h ▸ hy r'))
  -- every set of these points is closed
  have hclosed : ∀ A : Set K.Polyhedron, A ⊆ range y → IsClosed A := by
    intro A hA
    refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun t => isOpen_coinduced.2 ?_)
    refine (Set.Finite.isClosed ?_).isOpen_compl
    refine Set.Finite.of_finite_image
      (f := fun x : convexHull ℝ ((t : Finset E) : Set E) => (x : E))
      (((t : Finset E).powerset.finite_toSet.biUnion
        fun r _ => (Set.Subsingleton.finite (s := {z : E | ∃ r' : D, r'.1 = r ∧ (y r').1 = z})
          ?_)).subset ?_) Subtype.val_injective.injOn
    · rintro _ ⟨r₁, rfl, rfl⟩ _ ⟨r₂, h, rfl⟩
      rw [Subtype.ext h]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := hA hx
    have hxr : (x : E) = (y r).1 := by rw [hr]
    refine mem_iUnion₂.2 ⟨r.1, Finset.mem_powerset.2 ?_, r, rfl, hxr.symm⟩
    exact face_subset_of_mem r.2.1 t.2 (hy r) (hxr ▸ x.2)
  have hcpt : IsCompact (range y) :=
    hC.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hyC)
  have hdisc : DiscreteTopology (range y) := discreteTopology_iff_forall_isClosed.2 fun A => by
    rw [← preimage_image_eq A Subtype.val_injective]
    exact (hclosed _ (Subtype.coe_image_subset _ A)).preimage continuous_subtype_val
  have hfin : (range y).Finite := hcpt.finite ⟨hdisc⟩
  have := hfin.to_subtype
  have := Finite.of_injective (fun r => (⟨y r, mem_range_self r⟩ : range y))
    fun r r' h => hinj (Subtype.mk.inj h)
  exact Set.toFinite D

end Geometry.SimplicialComplex

namespace SpaceTriangulation

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homeomorphism of a triangulation of a nonempty space extends to a map on the ambient
space which is a bijection on the polyhedron, continuous on each face, and such that a compact
set meets the images of finitely many faces. -/
theorem exists_map [Nonempty X] [WeaklyLocallyCompactSpace X] (T : SpaceTriangulation X E) :
    ∃ f : E → X, BijOn f T.complex.space univ ∧
      (∀ s ∈ T.complex.faces, ContinuousOn f (convexHull ℝ (s : Set E))) ∧
      (∀ C : Set X, IsCompact C →
        {s ∈ T.complex.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) ∧
      ∀ x : T.complex.space, f x = T.homeo x := by
  classical
  set K := T.complex
  let f : E → X := fun x => if hx : x ∈ K.space then T.homeo ⟨x, hx⟩ else Classical.arbitrary X
  have hf : ∀ (x : E) (hx : x ∈ K.space), f x = T.homeo ⟨x, hx⟩ := fun x hx => dif_pos hx
  refine ⟨f, ⟨mapsTo_univ _ _, fun x hx y hy h => ?_, fun p _ => ?_⟩, fun s hs => ?_,
    fun C hC => ?_, fun x => hf x x.2⟩
  · rw [hf x hx, hf y hy] at h
    exact congrArg Subtype.val (T.homeo.injective h)
  · exact ⟨(T.homeo.symm p).1, (T.homeo.symm p).2,
      (hf _ (T.homeo.symm p).2).trans (T.homeo.apply_symm_apply p)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let ι : convexHull ℝ (s : Set E) → K.Polyhedron := fun x =>
      ⟨x.1, K.convexHull_subset_space hs x.2⟩
    have hι : Continuous ι :=
      continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng
    exact (T.homeo.continuous.comp hι).congr fun x => (hf _ _).symm
  have hD := K.finite_openFace_meet_of_isCompact
    (T.homeo.isCompact_preimage.2 hC)
  refine (hD.biUnion fun r hr => ?_).subset ?_ (s := ⋃ r ∈ _, {s ∈ K.faces | r ⊆ s})
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hr.1
    exact (T.isStarFinite v (K.down_closed hr.1 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))).subset fun s hs => ⟨hs.1, hs.2 hv⟩
  rintro s ⟨hs, _, ⟨x, hx, rfl⟩, hxC⟩
  have hxK := K.convexHull_subset_space hs hx
  obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace K hxK
  exact mem_iUnion₂.2 ⟨r, ⟨hr, ⟨x, hxK⟩, show T.homeo ⟨x, hxK⟩ ∈ C from hf x hxK ▸ hxC, hxr⟩, hs,
    face_subset_of_mem hr hs hxr hx⟩

end SpaceTriangulation
