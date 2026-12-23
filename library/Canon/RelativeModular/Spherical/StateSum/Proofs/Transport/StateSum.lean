/-
The state sum of an H-triangulation is unchanged by orientation-preserving homeomorphisms.
-/
import Canon.RelativeModular.Spherical.StateSum
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.Orientation

/-!
# The state sum carried along a homeomorphism

The state sum reads only the combinatorics of an H-triangulation, so it is unchanged when the
triangulation is carried along a homeomorphism. Invariance under orientation-preserving
homeomorphisms of pairs therefore follows from independence on one manifold.

## Main results

* `SpineCalculus.imageEdgeDirection`, `SpineCalculus.imageFaceBases`: the data carried along.
* `SpineCalculus.stateSum_image`: the state sums agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Manifold
open TuraevViro

universe w₁ w v u

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {L : Set M} {L' : Set M'}
  {H : HTriangulation M L}

/-- The edge directions of the image H-triangulation, the same as those of the old one. -/
def imageEdgeDirection (ε : H.EdgeDirection) (e : M ≃ₜ M') (hL : e '' L = L') :
    (imageHTriangulation H e hL).EdgeDirection where
  forward := ε.forward
  forward_self := ε.forward_self
  forward_swap := ε.forward_swap
  forward_perm := ε.forward_perm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G}

/-- A colouring carried along a homeomorphism is admissible if the old one is. -/
theorem isAdmissible_image {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (e : M ≃ₜ M')
    (hL : e '' L = L') : (imageColouring Φ e hL).IsAdmissible X :=
  hΦ

variable [PivotalCategoryB C]

/-- The dual bases at the faces of the image H-triangulation, the same as those of the old one. -/
def imageFaceBases {d : C → k} {c : H.tri.Edge → C} {ε : H.EdgeDirection}
    {π : H.tri.Tet → Equiv.Perm (Fin 4)} (B : H.FaceBases k 𝒞 X d c ε π) (e : M ≃ₜ M')
    (hL : e '' L = L') :
    (imageHTriangulation H e hL).FaceBases k 𝒞 X d c (imageEdgeDirection ε e hL) π where
  dim := B.dim
  vec := B.vec
  symmetrized := B.symmetrized
  span := B.span
  dual := B.dual

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The state sum is unchanged by homeomorphisms.** -/
theorem stateSum_image {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    {e : M ≃ₜ M'} (he : o.HomeomorphPreserves o' e) (hL : e '' L = L') {d b : C → k}
    (hC : RelativeModular.IsRelativeSpherical k 𝒞 X d)
    (hb : RelativeModular.IsStateSumWeight k 𝒞 X b) (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) (hπ : H.tri.IsPositiveNumbering o π)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) :
    (imageHTriangulation H e hL).stateSum o' d b (imageColouring Φ e hL)
        (isAdmissible_image hΦ e hL) (imageEdgeDirection ε e hL) π
        (isPositiveNumbering_imageTriangulation he hπ) A
        (fun c hc => imageFaceBases (B c hc) e hL) =
      H.stateSum o d b Φ hΦ ε π hπ A B :=
  rfl

/-- Independence of the data and of the H-triangulation on `(M', L')` gives invariance under an
orientation-preserving homeomorphism from `(M, L)` onto `(M', L')`. -/
theorem stateSum_eq_of_homeomorph {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {d b : C → k}
    {hC : RelativeModular.IsRelativeSpherical k 𝒞 X d}
    {hb : RelativeModular.IsStateSumWeight k 𝒞 X b} {φ : FirstCohomologyClass M G}
    {φ' : FirstCohomologyClass M' G}
    (indep : ∀ (H₁ : HTriangulation M' L') (Φ₁ : H₁.Colouring G) (hΦ₁ : Φ₁.IsAdmissible X)
        (ε₁ : H₁.EdgeDirection) (π₁ : H₁.tri.Tet → Equiv.Perm (Fin 4))
        (hπ₁ : H₁.tri.IsPositiveNumbering o' π₁) (A₁ : RelativeModular.RepresentativeSystem k 𝒞 X)
        (B₁ : ∀ c ∈ H₁.states Φ₁ ε₁ A₁, H₁.FaceBases k 𝒞 X d c ε₁ π₁)
        (H₂ : HTriangulation M' L') (Φ₂ : H₂.Colouring G) (hΦ₂ : Φ₂.IsAdmissible X)
        (ε₂ : H₂.EdgeDirection) (π₂ : H₂.tri.Tet → Equiv.Perm (Fin 4))
        (hπ₂ : H₂.tri.IsPositiveNumbering o' π₂) (A₂ : RelativeModular.RepresentativeSystem k 𝒞 X)
        (B₂ : ∀ c ∈ H₂.states Φ₂ ε₂ A₂, H₂.FaceBases k 𝒞 X d c ε₂ π₂),
        Φ₁.Represents φ' → Φ₂.Represents φ' →
          H₁.stateSum o' d b Φ₁ hΦ₁ ε₁ π₁ hπ₁ A₁ B₁ = H₂.stateSum o' d b Φ₂ hΦ₂ ε₂ π₂ hπ₂ A₂ B₂)
    (e : M ≃ₜ M') (he : o.HomeomorphPreserves o' e) (hL : e '' L = L')
    (hφ : FirstCohomologyClass.comap e φ' = φ)
    {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) {ε : H.EdgeDirection}
    {π : H.tri.Tet → Equiv.Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
    {A : RelativeModular.RepresentativeSystem k 𝒞 X}
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    {H' : HTriangulation M' L'} {Φ' : H'.Colouring G} (hΦ' : Φ'.IsAdmissible X)
    {ε' : H'.EdgeDirection} {π' : H'.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ' : H'.tri.IsPositiveNumbering o' π') {A' : RelativeModular.RepresentativeSystem k 𝒞 X}
    (B' : ∀ c ∈ H'.states Φ' ε' A', H'.FaceBases k 𝒞 X d c ε' π')
    (hr : Φ.Represents φ) (hr' : Φ'.Represents φ') :
    H.stateSum o d b Φ hΦ ε π hπ A B = H'.stateSum o' d b Φ' hΦ' ε' π' hπ' A' B' :=
  (stateSum_image he hL hC hb Φ hΦ ε π hπ A B).symm.trans
    (indep _ _ _ _ _ _ _ _ H' Φ' hΦ' ε' π' hπ' A' B' (Colouring.represents_image hr e hL hφ) hr')

end SpineCalculus
