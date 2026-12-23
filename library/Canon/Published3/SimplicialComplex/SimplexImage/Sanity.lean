/-
Tests for the bijection between the simplices of isomorphic complexes.
-/
import Canon.Published3.SimplicialComplex.SimplexImage
import Mathlib.Data.Fin.Rev

/-!
# Tests for `Published3.simplexEquiv`

* The vertices of the image, the inverse, composites, and faces.
* Example: the reversal of the order of four vertices on the edges of a tetrahedron.
* Non-example: a bijective simplicial map whose inverse is not simplicial.
-/

namespace Published3.SimplexImageSanity

open Finset

variable {U V W : Type*} [LinearOrder U] [LinearOrder V] [LinearOrder W]
  {J : AbstractSimplicialComplex U} {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W}

/-- The vertices of the image are the images of the vertices. -/
theorem mem_vertices_simplexEquiv (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) {q : ℕ} (s : K.Simplex q)
    (v : V) : e v ∈ (simplexEquiv e he he' q s).vertices ↔ v ∈ s.vertices := by
  simp [simplexEquiv]

/-- The inverse is the bijection of the inverse isomorphism. -/
theorem simplexEquiv_symm (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) (q : ℕ) :
    (simplexEquiv e he he' q).symm = simplexEquiv e.symm he' he q := rfl

/-- The bijection of a composite is the composite of the bijections. -/
theorem simplexEquiv_trans (e : U ≃ V) (f : V ≃ W)
    (he : J.IsCombinatorial K.toPreAbstractSimplicialComplex e)
    (he' : K.IsCombinatorial J.toPreAbstractSimplicialComplex e.symm)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f)
    (hf' : L.IsCombinatorial K.toPreAbstractSimplicialComplex f.symm) (q : ℕ) :
    ∃ h h', simplexEquiv (e.trans f) h h' q =
      (simplexEquiv e he he' q).trans (simplexEquiv f hf hf' q) :=
  ⟨fun s hs => by
      have := hf _ (he s hs)
      rwa [image_image] at this,
    fun s hs => by
      have := he' _ (hf' s hs)
      rwa [image_image] at this,
    Equiv.ext fun s => AbstractSimplicialComplex.Simplex.ext (by simp [simplexEquiv, image_image])⟩

/-- A face of a simplex goes to a face of its image. -/
theorem simplexEquiv_subset (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) {p q : ℕ} (s : K.Simplex p)
    (t : K.Simplex q) :
    (simplexEquiv e he he' p s).vertices ⊆ (simplexEquiv e he he' q t).vertices ↔
      s.vertices ⊆ t.vertices :=
  image_subset_image_iff e.injective

/-- The identity of the segment with the vertices `0`, `1` carries the vertex `0` to itself. -/
theorem simplexEquiv_refl :
    ∀ h h' : (⊤ : AbstractSimplicialComplex (Fin 2)).IsCombinatorial
        (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex (Equiv.refl _),
      (simplexEquiv (Equiv.refl (Fin 2)) h h' 0 ⟨{0}, singleton_nonempty _, rfl⟩).vertices =
        {0} :=
  fun _ _ => rfl

/-- The tetrahedron with the vertices `0, 1, 2, 3`. -/
abbrev tetrahedron : AbstractSimplicialComplex (Fin 4) := ⊤

/-- Reversing the order of the vertices is an automorphism of the tetrahedron. -/
theorem isCombinatorial_rev :
    tetrahedron.IsCombinatorial tetrahedron.toPreAbstractSimplicialComplex Fin.revPerm :=
  fun _ hs => Nonempty.image hs _

/-- Example: the reversal carries the edge `{0, 1}` to the edge `{2, 3}` and the side `{0, 1, 3}` to
the side `{0, 2, 3}`. -/
theorem simplexEquiv_rev :
    (simplexEquiv Fin.revPerm isCombinatorial_rev isCombinatorial_rev 1
        ⟨{0, 1}, insert_nonempty _ _, rfl⟩).vertices = {2, 3} ∧
      (simplexEquiv Fin.revPerm isCombinatorial_rev isCombinatorial_rev 2
        ⟨{0, 1, 3}, insert_nonempty _ _, rfl⟩).vertices = {0, 2, 3} := by
  decide

/-- Non-example: the identity is a simplicial map from two separate points to the segment between
them, but its inverse is not simplicial, and the `1`-simplices do not correspond. -/
theorem not_equiv_points_segment :
    (⊥ : AbstractSimplicialComplex (Fin 2)).IsCombinatorial
        (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex (Equiv.refl _) ∧
      IsEmpty ((⊥ : AbstractSimplicialComplex (Fin 2)).Simplex 1 ≃
        (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 1) := by
  refine ⟨fun s hs => Nonempty.image ?_ _, ⟨fun e => ?_⟩⟩
  · exact ((⊥ : AbstractSimplicialComplex (Fin 2)).isRelLowerSet_faces hs).1
  · obtain ⟨v, hv⟩ := (e.symm ⟨{0, 1}, insert_nonempty _ _, rfl⟩).mem
    have h := (e.symm ⟨{0, 1}, insert_nonempty _ _, rfl⟩).card_eq
    rw [hv, card_singleton] at h
    exact absurd h (by decide)

end Published3.SimplexImageSanity
