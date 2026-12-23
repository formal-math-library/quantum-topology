/-
The homomorphism on the first homology of a link complement that a multilink defines.
-/
import Canon.Published3.Knot.PeripheralClass

/-!
# The class of a multilink

An integer for each component of an oriented link in a 3-manifold makes the link a multilink.  It
defines a homomorphism from the first homology of the complement to the integers, and so an infinite
cyclic covering of the complement.  When all the integers are one, the homomorphism is the total
linking number with the link, which leads to the Alexander polynomial in one variable.

## Main definition

* `Published3.IsMultilinkClass o L m φ`: the homomorphism `φ` is that of the multilink `L(m)`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- The homomorphism `φ : H₁(M ∖ L; ℤ) → ℤ` is the **class of the multilink** `L(m)`, formed by the
oriented link `L` in the oriented 3-manifold `M` with the multiplicity `m i` of its `i`-th
component: the value of `φ` on the meridian of the `i`-th component is `m i`.

In a homology sphere the meridians generate the homology of the complement, so that there is only
one such homomorphism: its value on a closed curve is the sum of the linking numbers of the curve
with the components, each multiplied by the multiplicity.  For `m = 1` it is the total linking
number with the link.

See more: cimasoni-studying-multivariable-alexander p.3
Convention: any oriented 3-manifold, where the source has homology spheres; the homology is that of the complement, where the source has the exterior; a meridian has linking number `+1` with its component, as it has for the tubes that preserve orientation. -/
def IsMultilinkClass (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) (m : Fin n → ℤ)
    (φ : (AlgebraicTopology.singularChainComplexB ℤ L.complement).homology 1 →+ ℤ) : Prop :=
  ∀ T : Knot.Tube L, T.PreservesOrientation o →
    ∀ i, φ (peripheralClass T i 1 0) = m i

end Published3
