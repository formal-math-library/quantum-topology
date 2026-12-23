/-
The invariant of Witten, Reshetikhin and Turaev of integral homology spheres at roots of unity
of small order: statements.
-/
import Canon.WRT.Invariant
import Canon.Manifold3.HomologySphere

/-!
# Values of the WRT invariant of integral homology spheres at roots of unity of small order

* The theorem of Kirby, Melvin and Zhang: at a primitive sixth root of unity the invariant of
  Witten, Reshetikhin and Turaev of every integral homology sphere is `1`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The theorem of Kirby, Melvin and Zhang.  Let `ζ` be a primitive sixth root of unity and let
`M` be an integral homology sphere, with an orientation `o`.  Then the invariant `τ_ζ(M)` of
Witten, Reshetikhin and Turaev, normalised so that the 3-sphere has the value `1`, is equal to
`1`: the number `1` is a value of the invariant of level `6` of `(M, o)`, and it is the only one.

The invariant is formed with a fourth root `ζ^{1/4}` of `ζ`, and the statement holds for each of
them; in the variable `A` of the Kauffman bracket, `ζ^{1/4} = -A` and `ζ = A⁴`, and `-A` runs
through the fourth roots of `ζ` when `A` does.

Catalogue: qt-lem-6-m-1-for-every-integral-homology-sphere
First proved or stated (we believe): Kirby–Melvin–Zhang (1993), Quantum invariants at the sixth root of unity. -/
theorem isValue_six_iff_of_isIntegralHomologySphere (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡∂ 3) M) (o : Manifold.Orientation (𝓡∂ 3) M)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ) (t : ℂ) :
    IsValue 6 A M o t ↔ t = 1 :=
  sorry

end WRT
