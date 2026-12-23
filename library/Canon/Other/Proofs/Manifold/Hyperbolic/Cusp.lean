import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# Horoballs, cusp neighbourhoods and slope lengths

Horoballs of hyperbolic three-space, horospherical neighbourhoods of the cusps that belong to
boundary tori, and the length of a slope on the horospherical torus that bounds such a
neighbourhood.
-/

noncomputable section

namespace Canon

open Topology
open scoped MatrixGroups unitInterval

namespace UpperHalfSpace3

/-- An open horoball: the image of some region `{t > h}`, `h > 0`, above a horizontal plane under
a Poincaré extension of a Möbius transformation.


-/
def IsHoroball (B : Set UpperHalfSpace3) : Prop :=
  ∃ (g : SL(2, ℂ)) (h : ℝ), 0 < h ∧ B = (fun p => g • p) '' {p | h < p.height}

/-- The distance along a horosphere between two of its points, `2 sinh (d / 2)` for their
hyperbolic distance `d`. It is the Euclidean distance in the flat metric induced on the
horosphere; on a horizontal plane of height `h` it is the Euclidean distance divided by `h`.


-/
def horosphericalDist (p q : UpperHalfSpace3) : ℝ :=
  2 * Real.sinh (dist p q / 2)

end UpperHalfSpace3

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {U : Set M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The part of `M` made of the torus `e i` and of the points of `U` which correspond, under a
hyperbolic structure `φ` on `U`, to orbits meeting `B i`. -/
def cuspRegion (e : ι → Torus → M) (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (B : ι → Set UpperHalfSpace3) (i : ι) : Set M :=
  Set.range (e i) ∪
    Subtype.val '' (φ ⁻¹' (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) '' B i))

/-- The horoballs `B i` give embedded, pairwise disjoint horospherical neighbourhoods of the cusps
of the complete hyperbolic manifold `U`, the quotient `H³/Γ`, which is the interior of the
3-manifold `M`. The parametrised tori `e i` are disjoint and make up the boundary of `M`; two
translates of the horoballs meet only when they are equal and belong to the same torus, and the
image of `B i`, together with the torus `e i`, is a neighbourhood of that torus in `M`. No cusp is
left out: each parabolic element of `Γ`, one without fixed points but of arbitrarily small
displacement, keeps some translate of one of the horoballs.


-/
structure IsEmbeddedCuspNeighborhoods (e : ι → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (B : ι → Set UpperHalfSpace3) : Prop where
  isManifold : IsTopologicalManifoldWithBoundary 3 M
  eq_manifoldInterior : U = manifoldInterior 3 M
  isUniformizingGroup : IsUniformizingGroup Γ U
  isEmbedding : IsEmbedding fun x : (_ : ι) × Torus => e x.1 x.2
  iUnion_range : ⋃ i, Set.range (e i) = manifoldBoundary 3 M
  isHoroball : ∀ i, IsHoroball (B i)
  eq_of_inter_nonempty : ∀ i j (γ : Γ), (((fun p => γ • p) '' B i) ∩ B j).Nonempty →
    i = j ∧ (fun p => γ • p) '' B i = B j
  mem_nhdsSet : ∀ i, cuspRegion e φ B i ∈ 𝓝ˢ (Set.range (e i))
  exists_image_eq_of_parabolic : ∀ γ : Γ, (∀ p : UpperHalfSpace3, γ • p ≠ p) →
    (∀ ε > (0 : ℝ), ∃ p : UpperHalfSpace3, dist (γ • p) p < ε) →
    ∃ (i : ι) (δ : Γ), (fun p => (δ * γ * δ⁻¹) • p) '' B i = B i

/-- A curve of slope `s` on the torus `e i` is freely homotopic, inside that torus together with
the neighbourhood given by `B i`, to a loop which lifts to a path in `B i` from a point to its
translate by `γ`. This is meant in embedded cusp neighbourhoods, where `γ` then stabilises `B i`
and is the holonomy of the slope, up to the direction of the curve. -/
def RepresentsSlope (e : ι → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (B : ι → Set UpperHalfSpace3)
    (i : ι) (s : Slope) (γ : Γ) : Prop :=
  ∃ (c : C(Circle, Torus)) (w : C(I, UpperHalfSpace3)) (H : C(I × I, M)),
    IsEmbedding c ∧ s.IsRepresentedBy (Set.range c) ∧
    (∀ t, w t ∈ B i) ∧ w 1 = γ • w 0 ∧
    (∀ x, H x ∈ cuspRegion e φ B i) ∧ (∀ u, H (u, 0) = H (u, 1)) ∧
    (∀ t : I, H (0, t) = e i (c (Circle.exp (2 * Real.pi * t)))) ∧
    ∀ t : I, H (1, t) = φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w t))

/-- The slope `s` on the torus `e i` has length `L` in the embedded cusp neighbourhoods `B`: a
holonomy of the slope in the stabiliser of `B i` moves every point of the horosphere bounding
`B i` by `L` along the horosphere. In the flat metric of the bounding torus this is the length
of the closed geodesic in the class of the slope.


-/
def IsSlopeLength (e : ι → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (B : ι → Set UpperHalfSpace3)
    (i : ι) (s : Slope) (L : ℝ) : Prop :=
  IsEmbeddedCuspNeighborhoods e φ B ∧ ∃ γ : Γ, RepresentsSlope e φ B i s γ ∧
    ∀ p ∈ frontier (B i), horosphericalDist p (γ • p) = L

end Canon

end
