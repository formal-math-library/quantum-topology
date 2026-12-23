import Canon.Homfly.ClosedSkein
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Change of coefficients in the framed Homfly skein

## Main definitions

* `Published2.HomflyCoefficients.skeinMap r`: the map of framed Homfly skeins that a homomorphism
  `r` of commutative rings induces.
-/

noncomputable section

namespace Published2.HomflyCoefficients

open Homfly

variable {R R' : Type*} [CommRing R] [CommRing R'] (r : R →+* R') {F : Set ℂ} {x v : Rˣ} {z : R}
  {x' v' : R'ˣ} {z' : R'}

/-- The relations of the first skein go to relations of the second one. -/
private theorem span_le (hx : r x = x') (hv : r v = v') (hz : r z = z') :
    Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪
        circleRelators F v z) ≤
      (Submodule.span R' (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x' v' z' ∪
        circleRelators F v' z')).comap (Finsupp.mapRange.linearMap r.toSemilinearMap) := by
  obtain rfl : Units.map (r : R →* R') x = x' := Units.ext hx
  obtain rfl : Units.map (r : R →* R') v = v' := Units.ext hv
  subst hz
  refine Submodule.span_le.2 fun w hw => Submodule.subset_span ?_
  rcases hw with (⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)
    | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩
  · exact Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, by
      simp [Finsupp.mapRange_sub r.map_sub]⟩)
  · exact Or.inl (Or.inr ⟨φ, T, T', h1, h2, h3, h4, by simp [Finsupp.mapRange_sub r.map_sub]⟩)
  · exact Or.inr ⟨φ, T, T', h1, h2, h3, h4, by simp [Finsupp.mapRange_sub r.map_sub]⟩

/-- **Change of coefficients** in the framed Homfly skein of a plane surface `F`: a homomorphism `r`
of commutative rings that takes the parameters `x`, `v`, `z` of the first skein to the parameters
`x'`, `v'`, `z'` of the second one induces the map of skeins that sends the class of every framed
link to the class of the same link.

See more: przytycki-fundamentals-kbsm p.6
See more: bullock-przytycki-multiplicative p.1
See more: maulik-stable-pairs-homfly p.13
Convention: the sources have it for the Kauffman bracket skein module, as the map of which the universal coefficient property says that it becomes an isomorphism after the extension of scalars; the map is semilinear over `r`. -/
def skeinMap (hx : r x = x') (hv : r v = v') (hz : r z = z') :
    ClosedSkein F x v z →ₛₗ[r] ClosedSkein F x' v' z' :=
  Submodule.mapQ _ _ (Finsupp.mapRange.linearMap r.toSemilinearMap) (span_le r hx hv hz)

end Published2.HomflyCoefficients
