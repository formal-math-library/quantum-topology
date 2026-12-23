/-
Tests for the local homology of a finite-dimensional space at a point.
-/
import Canon.Lemmas.Links2.SingularHomology.SimplexFrame
import Canon.Published2.LocalHomology.Convex.Sanity
import Canon.Published2.LocalHomology.Frame

/-!
# Tests for the local homology of a finite-dimensional space at a point

* Every affine simplex with the given edge vectors has the value `1` at each of its interior points.
* The isomorphism depends only on the orientation of the basis, and the opposite orientation gives
  its negative.
* It is compatible with linear isomorphisms and with the isomorphisms between the local homologies
  at two points.
-/

namespace Published2.LocalHomologyFrameSanity

universe u

open CategoryTheory TopCat AlgebraicTopology Module LocalHomology

variable (R : Type u) [CommRing R] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The affine simplex with barycentre `x` spanned by the basis has the value `1`. -/
theorem frame_centre (b : Basis (Fin n) ℝ F) (x : F) :
    (frameIso R b x).hom.hom (PairHomotopy.simplexClass R (X := of F) {x}ᶜ
      (SingularSimplex.affine (frameSimplex b x))) = (1 : R) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact (one_smul R _).symm

/-- Any affine simplex with the edge vectors `b`, in this order, from its first vertex has the value
`1` at each point with positive barycentric coordinates. -/
theorem frame_simplex (b : Basis (Fin n) ℝ F) (a : Fin (n + 1) → F)
    (hb : ∀ i, b i = a i.succ - a 0) (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∀ k, 0 < t k) :
    (frameIso R b (SingularSimplex.affine a t)).hom.hom (PairHomotopy.simplexClass R (X := of F)
      {SingularSimplex.affine a t}ᶜ (SingularSimplex.affine a)) = (1 : R) := by
  rw [PairHomotopy.simplexClass_affine_eq_frameSimplex R a b hb ⟨t, ht, rfl⟩]
  exact frame_centre R b _

/-- Two isomorphisms with the same value at the class of a simplex are equal. -/
theorem frame_ext (b : Basis (Fin n) ℝ F) {x : F}
    {f g : (relativeSingularHomologyFunctor R n).obj (pair (of F) {x}ᶜ) ⟶ ModuleCat.of R R}
    (h : f.hom (PairHomotopy.simplexClass R (X := of F) {x}ᶜ
        (SingularSimplex.affine (frameSimplex b x))) =
      g.hom (PairHomotopy.simplexClass R (X := of F) {x}ᶜ
        (SingularSimplex.affine (frameSimplex b x)))) : f = g := by
  ext z
  obtain ⟨r, rfl⟩ := (PairHomotopy.bijective_smul_simplexClass R b x).2 z
  simp only [map_smul, h]

/-- Bases of the same orientation give the same isomorphism. -/
theorem frame_of_orientation_eq (b b' : Basis (Fin n) ℝ F) (h : b.orientation = b'.orientation)
    (x : F) : frameIso R b x = frameIso R b' x := by
  refine Iso.ext (frame_ext R b ?_)
  rw [frame_centre, PairHomotopy.simplexClass_frameSimplex_of_orientation_eq R b b' h, frame_centre]

/-- Bases of opposite orientations give opposite isomorphisms. -/
theorem frame_of_orientation_eq_neg (b b' : Basis (Fin (n + 1)) ℝ F)
    (h : b'.orientation = -b.orientation) (x : F) :
    (frameIso R b' x).hom = -(frameIso R b x).hom := by
  refine frame_ext R b' ?_
  rw [frame_centre, PairHomotopy.simplexClass_frameSimplex_of_orientation_eq_neg R b b' h]
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, neg_neg, frame_centre]

/-- A linear isomorphism carries the isomorphism given by a basis to the one given by the image of
the basis. -/
theorem frame_map {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (b : Basis (Fin n) ℝ F)
    (L : F ≃L[ℝ] F') (x : F) (g : of ({x}ᶜ : Set F) ⟶ of ({L x}ᶜ : Set F'))
    (w : g ≫ (pair (of F') {L x}ᶜ).hom = (pair (of F) {x}ᶜ).hom ≫ ofHom ⟨L, L.continuous⟩) :
    (relativeSingularHomologyFunctor R n).map
        (Arrow.homMk g (ofHom ⟨L, L.continuous⟩) w : pair (of F) {x}ᶜ ⟶ pair (of F') {L x}ᶜ) ≫
      (frameIso R (b.map L.toLinearEquiv) (L x)).hom = (frameIso R b x).hom := by
  have h := PairHomotopy.map_simplexClass R (X := of F) (Y := of F')
    (Arrow.homMk g (ofHom ⟨L, L.continuous⟩) w : pair (of F) {x}ᶜ ⟶ pair (of F') {L x}ᶜ)
    (ofHom ⟨L, L.continuous⟩) rfl (s := SingularSimplex.affine (frameSimplex b x))
    (fun t ht => PairHomotopy.affine_frameSimplex_ne b x ht)
    (s' := SingularSimplex.affine (frameSimplex (b.map L.toLinearEquiv) (L x))) fun t => by
      rw [affine_frameSimplex]
      refine Eq.trans ?_ (congrArg L (affine_frameSimplex b x t).symm)
      simp
  refine frame_ext R b ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, h, frame_centre, frame_centre]

/-- The isomorphisms at two points are compatible with the isomorphism between the local homologies
at the two points. -/
theorem frame_pointIso (b : Basis (Fin n) ℝ F) (x y : F) :
    pointIso R x y n ≪≫ frameIso R b y = frameIso R b x := by
  let g : of ({x}ᶜ : Set F) ⟶ of ({y}ᶜ : Set F) :=
    ofHom ⟨fun p => ⟨p.1 + (y - x), fun h => p.2 (by
      rw [Set.mem_singleton_iff] at h ⊢
      rw [eq_sub_of_add_eq h, sub_sub_cancel])⟩, by fun_prop⟩
  have h := PairHomotopy.map_simplexClass R (X := of F) (Y := of F)
    (Arrow.homMk g (ofHom ⟨fun p : F => p + (y - x), by fun_prop⟩) rfl :
      pair (of F) {x}ᶜ ⟶ pair (of F) {y}ᶜ) (ofHom ⟨fun p : F => p + (y - x), by fun_prop⟩) rfl
    (s := SingularSimplex.affine (frameSimplex b x))
    (fun t ht => PairHomotopy.affine_frameSimplex_ne b x ht)
    (s' := SingularSimplex.affine (frameSimplex b y)) fun t => by
      rw [affine_frameSimplex]
      refine Eq.trans ?_ (congrArg (· + (y - x)) (affine_frameSimplex b x t).symm)
      abel
  refine Iso.ext (frame_ext R b ?_)
  rw [Iso.trans_hom, LocalHomologyConvexSanity.pointIso_eq_translation R x y n g rfl,
    ModuleCat.hom_comp, LinearMap.comp_apply, h, frame_centre, frame_centre]

end Published2.LocalHomologyFrameSanity
