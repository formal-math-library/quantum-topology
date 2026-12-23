/-
H-triangulations, their colourings and directions carried along homeomorphisms.
-/
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.RelativeModular.Spherical.ClassPullback

/-!
# H-triangulations carried along a homeomorphism

A homeomorphism `e` from `M` onto `M'` carries a triangulation of `M` to one of `M'` with the same
combinatorics. An H-triangulation of `(M, L)` becomes one of `(M', e '' L)`, and a colouring that
represents the pullback of a class of `M'` becomes one that represents the class.

## Main definitions and results

* `SpineCalculus.imageTriangulation`: the triangulation followed by `e`.
* `SpineCalculus.imageHTriangulation`: the H-triangulation followed by `e`.
* `SpineCalculus.imageColouring`: the colouring with the same values.
* `SpineCalculus.Colouring.represents_image`: the class of the colouring carried along `e`.
-/

open TuraevViro

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The triangulation of `M'` with the tetrahedra and gluings of `T`, each tetrahedron mapped by
its map into `M` followed by the homeomorphism `e`. -/
def imageTriangulation (T : GluedTetrahedra M) (e : M ≃ₜ M') : GluedTetrahedra M' where
  Tet := T.Tet
  Face := T.Face
  fintypeTet := T.fintypeTet
  fintypeFace := T.fintypeFace
  side := T.side
  perm := T.perm
  perm_apex := T.perm_apex
  ideal := T.ideal
  ideal_perm := T.ideal_perm
  homeo := T.homeo.trans e

variable (T : GluedTetrahedra M) (e : M ≃ₜ M')

/-- The points of an edge of the image triangulation are the images of those of the old edge. -/
theorem edgeSet_imageTriangulation (E : T.Edge) :
    (imageTriangulation T e).edgeSet E = e '' T.edgeSet E := by
  ext p
  constructor
  · rintro ⟨t, s, x, hE, hx, hp⟩
    exact ⟨_, ⟨t, s, x, hE, hx, rfl⟩, hp⟩
  · rintro ⟨q, ⟨t, s, x, hE, hx, rfl⟩, hp⟩
    exact ⟨t, s, x, hE, hx, hp⟩

/-- The image of a quasi-regular triangulation is quasi-regular. -/
theorem isQuasiRegular_imageTriangulation (h : T.IsQuasiRegular) :
    (imageTriangulation T e).IsQuasiRegular :=
  ⟨h.1, fun t _ _ hxy => h.2 t (e.injective hxy)⟩

variable {L : Set M} {L' : Set M'}

/-- The H-triangulation of `(M', L')` obtained from one of `(M, L)` by a homeomorphism `e` with
`e '' L = L'`: the link consists of the same edges. -/
def imageHTriangulation (H : HTriangulation M L) (e : M ≃ₜ M') (hL : e '' L = L') :
    HTriangulation M' L' where
  tri := imageTriangulation H.tri e
  quasiRegular := isQuasiRegular_imageTriangulation H.tri e H.quasiRegular
  linkEdges := H.linkEdges
  two_edges t a x hx := by
    have h := H.two_edges t a x hx
    rw [← h]
    refine congrArg Set.ncard (Set.ext fun E => and_congr_right fun _ => ?_)
    exact (Set.ext_iff.1 (edgeSet_imageTriangulation H.tri e E) _).trans e.injective.mem_set_image
  union_edges :=
    ((Set.iUnion₂_congr fun E _ => edgeSet_imageTriangulation H.tri e E).trans
      (Set.image_iUnion₂ e _).symm).trans ((congrArg (e '' ·) H.union_edges).trans hL)

variable {G : Type*} [AddCommGroup G] {H : HTriangulation M L}

/-- The colouring of the image H-triangulation with the same values. -/
def imageColouring (Φ : H.Colouring G) (e : M ≃ₜ M') (hL : e '' L = L') :
    (imageHTriangulation H e hL).Colouring G where
  value := Φ.value
  value_perm := Φ.value_perm
  value_add := Φ.value_add

/-- A class takes equal values on two loops with the same points, whatever names their base
points have. -/
theorem toFun_eq_of_forall_eq {X : Type*} [TopologicalSpace X]
    (φ : FirstCohomologyClass X G) {a b : X} {γ : Path a a} {γ' : Path b b}
    (h : ∀ s, γ s = γ' s) : φ.toFun γ = φ.toFun γ' := by
  have hab : a = b := by simpa using h 0
  subst hab
  exact congrArg φ.toFun (Path.ext (funext h))

/-- A colouring that represents the pullback along `e` of a class of `M'` becomes, carried along
`e`, a colouring that represents this class. -/
theorem Colouring.represents_image {Φ : H.Colouring G} {φ : FirstCohomologyClass M G}
    {φ' : FirstCohomologyClass M' G} (hΦ : Φ.Represents φ) (e : M ≃ₜ M') (hL : e '' L = L')
    (hφ : FirstCohomologyClass.comap e φ' = φ) :
    (imageColouring Φ e hL).Represents φ' := by
  obtain ⟨ψ, hhom, htrans, hloop, hedge⟩ := hΦ
  refine ⟨fun {x y} γ => ψ (γ.map e.symm.continuous),
    fun γ γ' h => hhom _ _ (h.map (e.symm : C(M', M))),
    fun γ γ' => ?_, fun γ => ?_, fun t a b x y γ hγ => hedge t a b _ fun s => ?_⟩
  · dsimp only
    rw [Path.map_trans]
    exact htrans _ _
  · dsimp only
    rw [hloop, ← hφ]
    exact toFun_eq_of_forall_eq φ' fun s => e.apply_symm_apply (γ s)
  · obtain ⟨p, hp, hp'⟩ := hγ s
    exact ⟨p, hp, e.injective (hp'.trans (e.apply_symm_apply (γ s)).symm)⟩

end SpineCalculus
