/-
The characteristic sublink of a spin structure on a 3-manifold obtained by surgery.
-/
import Canon.Kirby.SurgeryMeridian

/-!
# Spin structures on surgered 3-manifolds as sublinks

Let `M` be the oriented 3-manifold obtained by surgery on a framed link `L` in the 3-sphere.  The
exterior of the link lies in the sphere and in `M`.  A spin structure of `M` and the spin structure
of the sphere restrict to two spin structures of the exterior, which differ by a class modulo 2, and
this class is given by its values on the meridians of the components.  The components on whose
meridian the two structures differ form the characteristic sublink of the spin structure.

## Main definitions

* `Published2.SpinSurgery.IsCharacteristicSublink σ g T C`: the components with index in `C` form
  the characteristic sublink of the spin structure `σ`.
* `Published2.SpinSurgery.PresentsSpin L C σ`: surgery on the framed link `L` gives the manifold,
  and its spin structure `σ` has the characteristic sublink `C`.
-/

open scoped Manifold ContDiff
open Metric

namespace Published2.SpinSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o} {n : ℕ}

/-- The components with index in `C` form the **characteristic sublink of the spin structure** `σ`
of the 3-manifold `M` obtained by surgery on a link `L` in the 3-sphere, where `T` is the tube of
`L` along which the surgery is done and `g` is the inclusion in `M` of the exterior of the link.

This means: on the exterior of the link, `σ` and the spin structure of the sphere differ by a class
modulo 2, and a component of `L` has its index in `C` exactly when this class is not zero on the
meridian of the component.  The value of the class on a meridian is written as `1` or `-1` in the
group of units of `ℤ`.

See more: bbc-spin-modular-categories p.9
See more: ohtsuki-problems-invariants p.145
See more: R. Kirby and P. Melvin, The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C), Appendix C
Convention: spin structures, so `d = 2` in the first source; the coefficient of the relative obstruction at a component is read on the meridian, which bounds the cocore of the handle; that `C` solves the characteristic equation of the linking matrix is a theorem, not part of the definition. -/
def IsCharacteristicSublink (σ : Manifold.SpinStructureB o p₀)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (C : Finset (Fin n)) : Prop :=
  ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
    (if i ∈ C then -1 else 1)

/-- The framed link `L` in the 3-sphere with the sublink `C` **presents the spin 3-manifold**
`(M, o, σ)`: surgery on `L` gives the smooth oriented manifold `(M, o)`, with some tube `T` of the
link and some inclusion `g` of the exterior, and `C` is the characteristic sublink of the spin
structure `σ` for this surgery.

See more: bbc-spin-modular-categories p.9
Original citation: Kirby, The Topology of 4-Manifolds.
See more: Massuyeau, Spin Borromean surgeries, arXiv:math/0104065, Section 2.6
Convention: a relation between a framed link with a sublink and a connected manifold with a spin structure; the sublink is given by the set of indices of its components. -/
def PresentsSpin (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (C : Finset (Fin n)) (σ : Manifold.SpinStructureB o p₀) : Prop :=
  IsManifold (𝓡 3) ∞ M ∧
    ∃ (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T C

end Published2.SpinSurgery
